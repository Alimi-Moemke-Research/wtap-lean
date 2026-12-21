module

public import Uniform.Frontier.RealRowsCore
public import Uniform.Frontier.RealSchedulesCore
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
From a paid schedule to real feasibility of the compiled binary system,
and from any feasible solution back to a paid schedule. The first
implication also justifies the natural subtraction in each suffix row.
-/
namespace WTAP.Time.Schedule.Raw
open Finset Price BinarySystem Exec

variable {L E : Type} {n : ℕ} [Fintype L]
variable [Fintype E] {D : Tree (Fin n) E} {A : Arms D L} {path : L → Finset E}
    {O : Options A path} {x : L → ℝ} {c : E → Counts n} {μ k : ℝ} {P : E → ℕ → ℝ → ℝ}
    (R : Raw L E n)

/-- Alignment between input arrays and the mathematical schedule. -/
structure Encodes (O : Options A path) (x : L → ℝ) (c : E → Counts n)
    (μ k : ℝ) (P : E → ℕ → ℝ → ℝ) : Prop where
  time : R.stage = O.atTime
  shape : R.seg = O.seg
  bank : ∀ l, (R.D:ℝ) * (2 * μ * x l) = R.bank l
  request : ∀ e (i : Fin n), (R.D:ℝ) * (c e).request μ (P e) i.val = R.request e i
  tolerance : (R.D:ℝ) * k = R.tolerance

variable {R : Raw L E n} (hr : R.Encodes O x c μ k P)
variable [DecidableEq L] [DecidableEq E]
include hr

theorem Encodes.matrix_eq : R.system.mat = O.matrix := by
  funext i j
  rcases i with p|a <;> rcases j with l|b <;>
    simp [System.mat,system,entry,Options.matrix,Options.serves,hr.time,hr.shape]
  by_cases h : b.2 ≤ O.atTime p.1 p.2 <;> simp [h,← not_le]

omit [DecidableEq L] [DecidableEq E] in
theorem Encodes.need_eq (e : E) (v : Fin n) :
    (R.D:ℝ) * suffix v (fun t => (c e).request μ (P e) t.val) = R.need e v := by
  simp only [need,suffix,mul_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro t _
  split <;> simp [hr.request]

omit [DecidableEq L] [DecidableEq E] in
theorem Encodes.supply_eq : (R.D:ℝ) * ((∑ l, 2 * μ * x l) + k) = R.supply := by
  simp only [supply,Nat.cast_add,Nat.cast_sum,mul_add,mul_sum,hr.bank,hr.tolerance]

variable {w : L → Choice → ℝ}

/-- The slack is suffix service minus the requested lower bound. -/
noncomputable def lift (A : Arms D L) (c : E → Counts n) (μ k : ℝ)
    (P : E → ℕ → ℝ → ℝ) (w : L → Choice → ℝ) : Col L E n → ℝ :=
  Sum.elim (Function.uncurry w)
    (fun a => suffix a.2 (Price.load A.M w a.1) -
      (suffix a.2 (fun t => (c a.1).request μ (P a.1) t.val) - k))

theorem Encodes.lift_eq (hw : Paid A x c μ k P w) :
    let y := lift A c μ k P w
    (∀ i, 0 ≤ y i) ∧ ∀ e (v : Fin n),
      (R.D:ℝ) * total R.system.mat y (.inr (e,v)) + R.need e v = R.supply := by
  intro y
  refine ⟨?_,?_⟩
  · rintro (⟨l,j⟩|⟨e,v⟩)
    · exact hw.nonneg l j
    · exact sub_nonneg.mpr ((Options.sufficient (A := A) w _ e v k).mp
        (hw.tail e v.val v.isLt.le))
  · intro e v
    rw [hr.matrix_eq, O.suffix_row, ← hr.need_eq, ← hr.supply_eq]
    change (R.D:ℝ) * ((∑ l, ∑ j, w l j) - suffix v (Price.load A.M w e) +
      (suffix v (Price.load A.M w e) -
       (suffix v (fun t => (c e).request μ (P e) t.val) - k))) + _ = _
    simp_rw [hw.total]
    ring

theorem Encodes.covered (hw : Paid A x c μ k P w) (e : E) (v : Fin n) :
    R.need e v ≤ R.supply := by
  obtain ⟨hn,hs⟩ := hr.lift_eq hw
  have hh : 0 ≤ total R.system.mat (lift A c μ k P w) (.inr (e,v)) := by
    refine sum_nonneg fun i _ => ?_
    split <;> first | exact hn i | exact le_rfl
  exact Nat.cast_le (α := ℝ) |>.mp ((le_add_of_nonneg_left
    (mul_nonneg (Nat.cast_nonneg _) hh)).trans_eq (hs e v))

/-- The nonnegative system is feasible without assuming a solver succeeds. -/
theorem Encodes.feasible (hw : Paid A x c μ k P w) :
    R.system.feasible (lift A c μ k P w) := by
  obtain ⟨hn,hs⟩ := hr.lift_eq hw
  refine ⟨hn,?_⟩
  rintro (l|⟨e,v⟩)
  · rw [hr.matrix_eq, O.budget_row]
    change (R.D:ℝ) * (∑ j, w l j) = R.bank l
    rw [hw.total,hr.bank]
  · change (R.D:ℝ) * _ = ((R.supply - R.need e v : ℕ):ℝ)
    rw [Nat.cast_sub (hr.covered hw e v)]
    exact eq_sub_iff_add_eq.mpr (hs e v)

/-- Any feasible output, including one with large or non-basic support,
gives valid service and exactly the required per-portion cost. -/
theorem Encodes.decode (hw : Paid A x c μ k P w) {y : Col L E n → ℝ}
    (hy : R.system.feasible y) : Paid A x c μ k P (Options.read y) := by
  have hp : (0:ℝ) < R.D := Nat.cast_pos.mpr R.positive
  have hk : 0 ≤ k := nonneg_of_mul_nonneg_right
    ((Nat.cast_nonneg _).trans_eq hr.tolerance.symm) hp
  have bank (l : L) : ∑ j, Options.read y l j = 2 * μ * x l := by
    apply mul_left_cancel₀ hp.ne'
    rw [hr.bank,← O.budget_row,← hr.matrix_eq]
    exact hy.2 (.inl l)
  refine ⟨fun l j => hy.1 (.inl (l,j)),bank,?_⟩
  intro e
  apply suffix_tail _ _ _ hk
  intro v
  simp only [pad_val]
  have hh := hy.2 (.inr (e,v))
  change (R.D:ℝ) * _ = ((R.supply - R.need e v : ℕ):ℝ) at hh
  rw [hr.matrix_eq,O.suffix_row,Nat.cast_sub (hr.covered hw _ _),
    ← hr.supply_eq,← hr.need_eq,← mul_sub] at hh
  simp_rw [bank] at hh
  have he := mul_left_cancel₀ hp.ne' hh
  linarith only [he,hy.1 (.inr (e,v))]

#print axioms Encodes.feasible
#print axioms Encodes.decode
end WTAP.Time.Schedule.Raw
