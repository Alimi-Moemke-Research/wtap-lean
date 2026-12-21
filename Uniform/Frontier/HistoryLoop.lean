module

public import Uniform.Frontier.HistoryCore
public import Uniform.Frontier.RepairBatchTime

@[expose] public section

/-!
Run one visit per vertex. A unary counter is kept with the support
table. The cap allows the full bit increment at every vertex, even
when the table at the previous vertex used the entire support budget.
If a malformed state would exceed the cap, the old table is retained.
-/
namespace WTAP.Frontier.History
open WTAP.Time Trimming Turing.MultiTapeTM ComputableInPolyTime

abbrev Job := Context × Allocation.Prepared
abbrev jobEnc := encProd contextEnc Allocation.preparedEnc
abbrev Cursor := ℕ × Compress.Table
abbrev cursorEnc := encProd encUnary Compress.tableEnc

def limit (cost : Bill) (j : Job) : ℕ :=
  let n := j.1.2.2.length
  Repair.cap (1 + n + edges j.1.1) (n * 3)
    (1 + ScheduleData.vertices j.1 * cost j.1 j.2)

def step (f : Visit) (cost : Bill) (j : Job) (s : Cursor) : Cursor :=
  let u := f j.1 j.2 s.1 s.2
  (s.1 + 1, if decide ((Compress.tableEnc u).length ≤ limit cost j) then u else s.2)

def atTime (f : Visit) (cost : Bill) (j : Job) (n : ℕ) :=
  (step f cost j)^[n] (0,Trace.initial j.1)

def run (f : Visit) (cost : Bill) (j : Job) :=
  (atTime f cost j (ScheduleData.vertices j.1)).2

def pack (f : Visit) (cost : Bill) (j : Job) :=
  Codec.serialize (run f cost j)

variable {f : Visit} {cost : Bill}

theorem growth (f : Visit) (cost : Bill) (j : Job) (s : Cursor) :
    (cursorEnc (step f cost j s)).length ≤ (cursorEnc s).length + (2 + limit cost j) := by
  simp only [cursorEnc,length_encProd,encUnary_apply,List.length_replicate,step,decide_eq_true_eq]
  split <;> omega

theorem limit_time (hc : Affordable cost) :
    ComputableInPolyTime (limit cost) jobEnc encUnary := by
  have x := fst contextEnc Allocation.preparedEnc
  have n := Trace.count_time.comp x
  have b := unary_add' (unary_add' (const 1) n) (edges_time x.fst')
  have w := unary_add' (const 1) (unary_mul' (ScheduleData.vertices_time.comp x) hc)
  exact Repair.cap_time.comp (b.prod ((unary_mul' n (const 3)).prod w))

theorem step_time (hf : Fast f) (hc : Affordable cost) :
    ComputableInPolyTime (fun z : Job × Cursor => step f cost z.1 z.2)
      (encProd jobEnc cursorEnc) cursorEnc := by
  have j := fst jobEnc cursorEnc
  have s := snd jobEnc cursorEnc
  unfold Fast at hf
  have u := hf.comp (j.fst'.prod (j.snd'.prod s))
  have ok := unary_le.comp (((Repair.encoded_time Compress.tableEnc).comp u).prod
    ((limit_time hc).comp j))
  exact (unary_succ.comp s.fst').prod (ok.ite u s.snd')

theorem run_time (hf : Fast f) (hc : Affordable cost) :
    ComputableInPolyTime (run f cost) jobEnc Compress.tableEnc := by
  have x := fst contextEnc Allocation.preparedEnc
  have b := unary_add' (const 2) (limit_time hc)
  have loop := iterateWithInput_of_bounded_growth (step := step f cost)
    (ScheduleData.vertices_time.comp x) ((const 0).prod (Trace.initial_time.comp x))
    (step_time hf hc) ⟨b.polyBounded,growth f cost⟩
  exact loop.snd'

theorem pack_time (hf : Fast f) (hc : Affordable cost) :
    ComputableInPolyTime (pack f cost) jobEnc encBits :=
  Codec.serialize_time.comp (run_time hf hc)

#print axioms pack_time
end WTAP.Frontier.History
