module

public import Uniform.Frontier.First

@[expose] public section


/-!
Choose the first heavy outgoing edge, then the first closed bin
containing its load. Both choices use integer comparisons. Return the
selected bonus array, which is the only part needed by the LP compiler.
-/
namespace WTAP.Frontier.Selection
open WTAP.Time Trimming ScheduleData
open Schedule.Choice

def inside (D q b : ℕ) :=
  decide ((16+b)*D ≤ 32*q) && decide (32*q ≤ (16+b+1)*D)

def index (D q : ℕ) := first 16 (inside D q) 0

def heavy := List.ofFn fun b : Fin 16 => Branch.table (.heavy b)
def light := List.ofFn fun b : Fin 16 => Branch.table (.light b)

def load (x : Context) (v e : ℕ) :=
  if decide (source x.1 e = v) then (counts x.2.2 e v).2.2 else 0

def winner (x : Context) (v : ℕ) :=
  first (edges x.1) (fun e => decide (x.2.1 < 2 * load x v e)) (edges x.1)

def fork (x : Context) (v e : ℕ) :=
  let j := winner x v
  let b := index x.2.1 (load x v j)
  if decide (j < edges x.1) then
    if decide (e = j) then heavy.getD b [] else light.getD b []
  else Branch.pBase

theorem index_spec (D q : ℕ) : index D q = (bin D q).1.val := by
  have eq (b : Fin 16) : inside D q b.val = test D q b := by
    apply Bool.eq_iff_iff.mpr
    rw [test,decide_eq_true_eq,inside,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,Branch.A]
  rw [index,first_spec _ _ eq]
  simp only [bin]
  cases (scan (test D q) (List.finRange 16)).1 <;> rfl

variable (I : Input) (v : Raw.Vertices I) (e : Fin I.e)

noncomputable def old (j : Fin I.e) := if (Raw.tree I).src j = v then ((table I).counts j v).q else 0

theorem grid : (context I.raw).2.1 = (table I).D := by rw [context,materialize_spec]
theorem size : edges (context I.raw).1 = I.e := edges_eq I

theorem load_spec : load (context I.raw) v.val e.val = old I v e := by
  have hc : counts (context I.raw).2.2 e.val v.val = triple ((table I).counts e v) :=
    counts_spec I e v
  have hs : source (context I.raw).1 e.val = ((Raw.tree I).src e).val := source_eq I e
  rw [load,hs,hc,old]
  by_cases h : (Raw.tree I).src e = v
  · simp [h,triple]
  · have hn := mt Fin.ext h
    simp [h,hn]

theorem winner_spec : winner (context I.raw) v.val =
    ((scan (fun j => decide ((table I).D < 2 * old I v j)) (List.finRange I.e)).1.map
      Fin.val).getD I.e := by
  rw [winner,size,grid]
  exact first_spec _ _ (fun j => by rw [load_spec]) _

theorem fork_spec : fork (context I.raw) v.val e.val =
    Branch.table (((table I).fork (Raw.tree I) (List.finRange I.e) v).1 e) := by
  rw [fork,winner_spec,size,grid]
  change _ = Branch.table ((pick (List.finRange I.e) (table I).D (old I v)).1 e)
  simp only [pick]
  cases h : (scan (fun j => decide ((table I).D < 2 * old I v j)) (List.finRange I.e)).1 with
  | none => simp [Branch.table]
  | some i =>
    have hi := i.isLt
    by_cases he : e = i
    · subst e
      simp only [Option.map_some,Option.getD_some,hi,decide_true,ite_true,load_spec,index_spec,
        heavy,Raw.tab_get]
    · have hne : e.val ≠ i.val := mt Fin.ext he
      simp only [Option.map_some,Option.getD_some,hi,decide_true,ite_true,load_spec,index_spec,
        he,hne,decide_false,Bool.false_eq_true,ite_false,light,Raw.tab_get]

#print axioms fork_spec
end WTAP.Frontier.Selection
