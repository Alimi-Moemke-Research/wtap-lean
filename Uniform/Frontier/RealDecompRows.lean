module

public import Uniform.Frontier.RealOddBox

@[expose] public section

/-!
Odd-cut coefficients and the cover hull from WTAP.Separation.
These definitions describe an individual row without listing all odd sets.
-/
noncomputable section
namespace WTAP.Local.Separation
open Finset
open scoped Classical

/-- The left side of the original odd-cut inequality, including the
slacks of all tree rows in the boundary. -/
def rowValue {E L : Type} [DecidableEq E] [Fintype L] (P : L → Finset E) (x : L → ℝ) (B : Finset E) : ℝ :=
  crossing P x B + ∑ e ∈ B, (Local.load P x e - 1)

section LinearRow

variable {E L : Type} [DecidableEq E] (P : L → Finset E)

/-- Explicit integer coefficients of the separating half-space. -/
def coeff (B : Finset E) (l : L) : ℕ :=
  (P l ∩ B).card + if Odd (P l ∩ B).card then 1 else 0

theorem coeff_bound (B : Finset E) (l : L) : coeff P B l ≤ B.card + 1 := by
  exact Nat.add_le_add (card_le_card inter_subset_right) (by split <;> decide)

variable [Fintype L]

theorem row_linear (x : L → ℝ) (B : Finset E) :
    rowValue P x B = (∑ l, (coeff P B l : ℝ) * x l) - B.card := by
  have he : (∑ e ∈ B, Local.load P x e) =
      ∑ l, ((P l ∩ B).card : ℝ) * x l := by
    unfold Local.load
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    rw [sum_ite_mem,inter_comm,sum_const,nsmul_eq_mul]
  unfold rowValue crossing
  rw [sum_sub_distrib,he,sum_const,nsmul_eq_mul,mul_one,← add_sub_assoc,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro l _
  unfold coeff
  split <;> simp [add_mul,add_comm]

theorem separating_halfspace (x : L → ℝ) {B : Finset E} (hb : Odd B.card)
    (hv : rowValue P x B < 1) :
    (∑ l, (coeff P B l : ℝ) * x l) < B.card + 1 ∧
      ∀ y, OddFeasible P y → (B.card : ℝ) + 1 ≤ ∑ l, (coeff P B l : ℝ) * y l := by
  rw [row_linear] at hv
  refine ⟨by linarith, fun y hy => ?_⟩
  have hh : 1 ≤ rowValue P y B := hy.odd B hb
  rw [row_linear] at hh
  linarith

end LinearRow

variable {E L I : Type} [DecidableEq E]

/-- Convex hull of ordinary zero-one covers. -/
def InHull (P : L → Finset E) (x : L → ℝ) : Prop :=
  ∃ D : Law (Finset L), (∀ i e, Hits P (D.out i) e) ∧
        ∀ l, D.prob (fun S => l ∈ S) = x l

#print axioms row_linear
end WTAP.Local.Separation
end
