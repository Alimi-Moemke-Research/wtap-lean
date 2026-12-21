module

public import Uniform.Frontier.TraceTerminal
public import Uniform.Frontier.RepairVisit
public import Uniform.Frontier.RepairBatchTime

@[expose] public section

/-!
Run the bounded repair fold on the events extracted from the computed
solution. The list agreement is the one proved by Events.of_result for
every visit with the same rational allocation.
-/
namespace WTAP.Frontier.Trace
open WTAP.Time Trimming Turing.MultiTapeTM

def repair (x : Context) (xs : List ℚ) (i : ℕ) (t : Compress.Table) :=
  Repair.batch (Events.paths x) (Events.visit x xs i) t

theorem repair_time {γ : Type} {src : γ ↪ Tape} {x : γ → Context} {xs : γ → List ℚ}
    {i : γ → ℕ} {t : γ → Compress.Table} (hx : ComputableInPolyTime x src contextEnc)
    (hs : ComputableInPolyTime xs src Compress.wEnc) (hi : ComputableInPolyTime i src encUnary)
    (ht : ComputableInPolyTime t src Compress.tableEnc) :
    ComputableInPolyTime (fun z => repair (x z) (xs z) (i z) (t z)) src Compress.tableEnc :=
  Repair.batch_time (Events.paths_time.comp hx) (Events.visit_of_time hx hs hi) ht

theorem repair_grid {d : ℕ} (x : Context) {xs : List ℚ} (i : ℕ) {t : Compress.Table}
    (ht : OnGrid d t.2) (hs : OnGrid d xs) : OnGrid d (repair x xs i t).2 :=
  Repair.batch_grid _ ht (Events.visit_grid x xs i hs)

variable {I : Input} {m : Schedule.Mode (Fin I.e)} {w : Weights I}
    {xs : List ℚ} {i : ℕ} {D : State I} {t : Compress.Table}

theorem repair_spec (hw : Allocation.Paid I m w)
    (he : Events.visit (context I.raw) xs i = (Events.order I i).map (Events.event I w))
    (hi : i < I.N) (v : Codec.View (realOrder I) D t) (hd : Uses D (allow I (i+1))) :
    let u := repair (context I.raw) xs i t
    u.1.length ≤ t.1.length + xs.length ∧
      ∃ Q : State I, Nonempty (Codec.View (realOrder I) Q u) ∧ Repaired I w i D Q := by
  let : DecidableEq (RealPiece I) := fun p q => Classical.propDecidable (p = q)
  have hn : ∀ l c, 0 ≤ w l c := fun l c => Rat.cast_nonneg.mp (hw.nonneg l c)
  have hl := Events.visit_length (context I.raw) xs i
  rw [he,List.length_map] at hl
  obtain ⟨len,step⟩ := Repair.visit_spec (realOrder I) (outLab I.e) (Events.plan I)
    w v i hi hd hn (Events.order I i) (Events.order_spec I i).1 (by
      ext a
      exact List.mem_toFinset.trans ((Events.order_spec I i).2 a))
  rw [repair,Events.paths_spec,he]
  exact ⟨len.trans (Nat.add_le_add_left hl _),step⟩

#print axioms repair_time
#print axioms repair_spec
end WTAP.Frontier.Trace
