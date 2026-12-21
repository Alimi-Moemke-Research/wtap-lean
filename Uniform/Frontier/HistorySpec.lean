module

public import Uniform.Frontier.HistoryBound

@[expose] public section

/-!
The actual encoded tables follow a sequence of real laws. The sequence
in the proof records previous states only as witnesses. The loop retains
just its current state and the read-only parameters.
-/
namespace WTAP.Frontier.History
open WTAP.Time Trimming

def Replay (I : Input) (g : ℝ) (Φ : Trace.Gain I) (w : Trace.Weights I)
    (n : ℕ) (D : Trace.State I) : Prop :=
  ∃ U : ℕ → Trace.State I, U 0 = Law.empty _ ∧
    (∀ i < n, Trace.Step I g Φ w i (U i) (U (i+1))) ∧ U n = D

variable {f : Visit} {cost : Bill} {I : Input} {z : Allocation.Prepared}
    {g : ℝ} {Φ : Trace.Gain I} {w : Trace.Weights I} {n : ℕ} {D Q : Trace.State I}

theorem Replay.append (h : Replay I g Φ w n D) (hs : Trace.Step I g Φ w n D Q) :
    Replay I g Φ w (n+1) Q := by
  obtain ⟨U,h₀,prev,rfl⟩ := h
  refine ⟨fun i => if i ≤ n then U i else Q,by simp [h₀],?_,by simp⟩
  intro i hi
  by_cases h : i = n
  · subst i
    simpa using hs
  · have lt : i + 1 ≤ n := by omega
    simpa only [ite_eq_left (show i ≤ n by omega),ite_eq_left lt] using prev i lt

theorem atTime_spec (h : Advances f cost I z g Φ w) (hn : n ≤ I.N) :
    let s := atTime f cost (context I.raw,z) n
    s.1 = n ∧ digits (Codec.common s.2.2) ≤ 1 + n * cost (context I.raw) z ∧
      ∃ D : Trace.State I, Nonempty (Codec.View (realOrder I) D s.2) ∧
        Uses D (Trace.allow I n) ∧ D.support.card ≤ 1 + Fintype.card (RealPiece I) + I.e ∧
          Replay I g Φ w n D := by
  induction n with
  | zero =>
    exact ⟨rfl,by rw [Nat.zero_mul,Nat.add_zero]; exact (initial_width _).le,
      Law.empty _,Trace.initial_spec I,Trace.initial_usage I,initial_size I,
      fun _ => Law.empty _,rfl,fun _ hi => False.elim (Nat.not_lt_zero _ hi),rfl⟩
  | succ n ih =>
    obtain ⟨clock,width,D,⟨v⟩,hd,hs,hp⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨inc,Q,⟨u⟩,hq,size⟩ := h hn v hd hs
    have grow := inc.trans (Nat.add_le_add_right width _)
    rw [Nat.add_assoc,← Nat.succ_mul] at grow
    have ok := fits u hn size grow
    change (atTime f cost (context I.raw,z) n).1 = n at clock
    rw [show atTime f cost (context I.raw,z) (n+1) =
      step f cost (context I.raw,z) (atTime f cost (context I.raw,z) n) from
      Function.iterate_succ_apply' _ _ _]
    simp only [step,clock,decide_eq_true_eq,ite_eq_left ok]
    exact ⟨trivial,grow,Q,⟨u⟩,hq.1,size,hp.append hq⟩

theorem run_spec (h : Advances f cost I z g Φ w) :
    let t := run f cost (context I.raw,z)
    digits (Codec.common t.2) ≤ 1 + I.N * cost (context I.raw) z ∧
    ∃ U : ℕ → Trace.State I, U 0 = Law.empty _ ∧
      (∀ i < I.N, Trace.Step I g Φ w i (U i) (U (i+1))) ∧
      Nonempty (Codec.View (realOrder I) (U I.N) t) ∧
      (U I.N).support.card ≤ 1 + Fintype.card (RealPiece I) + I.e := by
  obtain ⟨_,width,_,v,_,size,U,h₀,steps,rfl⟩ := atTime_spec h (le_refl I.N)
  simp only [run,ScheduleData.vertices_spec]
  exact ⟨width,U,h₀,steps,v,size⟩

theorem pack_spec (h : Advances f cost I z g Φ w) :
    ∃ (U : ℕ → Trace.State I) (d : ℕ), U 0 = Law.empty _ ∧
      (∀ i < I.N, Trace.Step I g Φ w i (U i) (U (i+1))) ∧
      Packed (realOrder I) (U I.N) d (pack f cost (context I.raw,z)) ∧
      (U I.N).support.card ≤ 1 + Fintype.card (RealPiece I) + I.e ∧
      digits d ≤ 1 + I.N * cost (context I.raw) z := by
  obtain ⟨width,U,h₀,steps,⟨v⟩,size⟩ := run_spec h
  exact ⟨U,_,h₀,steps,v.packed,size,width⟩

#print axioms pack_spec
end WTAP.Frontier.History
