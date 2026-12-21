module

public import Uniform.Frontier.RealGeometryCore
public import Uniform.Frontier.RealPricesCore
public import Uniform.Frontier.FeasibleSpec

@[expose] public section

/-!
The binary cost and suffix rows of WTAP.RatSchedule. Each option
contributes its weight at a single stage of the schedule.
-/
noncomputable section
namespace WTAP.Exec.Options

open Finset Price BinarySystem
open scoped Classical

variable {E L : Type} [Fintype L] [Fintype E] {n : ℕ} {D : Tree (Fin n) E}
    {A : Arms D L} {path : L → Finset E} (O : Options A path)

/-- An option contributes to the suffix at v if its execution time
is at least v and the option serves the designated edge. -/
def serves (p : L × Choice) (e : E) (v : Fin n) : Prop :=
  v ≤ O.atTime p.1 p.2 ∧ e ∈ O.seg p.1 p.2

theorem suffix_options (w : L → Choice → ℝ) (e : E) (v : Fin n) :
    suffix v (Price.load A.M w e) =
      ∑ p : L × Choice, if O.serves p e v then w p.1 p.2 else 0 := by
  rw [Fintype.sum_prod_type, suffix]
  simp only [Price.load, ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single (O.atTime l j)]
  · by_cases h : v ≤ O.atTime l j <;> simp [O.eqn,serves,h,mul_ite]
  · intro t _ ht
    simp [O.eqn,Ne.symm ht]
  · simp

/-- The suffix inequality in the orientation used for the binary system. -/
theorem sufficient (w : L → Choice → ℝ) (R : ℕ → ℝ) (e : E) (v : Fin n)
    (k : ℝ) :
    tailSum n v.val (fun t => R t - pad (Price.load A.M w e) t) ≤ k ↔
    suffix v (fun t => R t.val) - k ≤ suffix v (Price.load A.M w e) := by
  rw [tail_reindex]
  simp only [pad_val]
  have hs : suffix v (fun t => R t.val - Price.load A.M w e t) =
      suffix v (fun t => R t.val) - suffix v (Price.load A.M w e) := by
    unfold suffix
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    by_cases h : v ≤ t <;> simp [h]
  rw [hs]
  constructor <;> intro h <;> linarith only [h]


/-- Variables are options and slacks. Equations are budgets and suffixes. -/
def matrix : (L × Choice) ⊕ (E × Fin n) → L ⊕ (E × Fin n) → Prop
  | .inl p, .inl l => l = p.1
  | .inr _, .inl _ => False
  | .inl p, .inr a => ¬ O.serves p a.1 a.2
  | .inr a, .inr b => a = b

variable (y : (L × Choice) ⊕ (E × Fin n) → ℝ)

/-- Read the four option weights from the solution, dropping slack coordinates. -/
def read (l : L) (j : Choice) : ℝ := y (.inl (l,j))

theorem budget_row (l : L) :
    total O.matrix y (.inl l) = ∑ j, read y l j := by
  rw [total, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [matrix]
  rw [sum_eq_single l]
  · simp [read]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem suffix_row (e : E) (v : Fin n) :
    total O.matrix y (.inr (e,v)) =
      (∑ l, ∑ j, read y l j) - suffix v (Price.load A.M (read y) e) + y (.inr (e,v)) := by
  rw [total, Fintype.sum_sum_type, O.suffix_options]
  simp only [matrix]
  congr 1
  swap
  · rw [sum_eq_single (e,v)]
    · exact ite_eq_left rfl
    · exact fun a _ ha => ite_eq_right ha
    · simp
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_sub_distrib]
  apply sum_congr rfl
  intro l _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : O.serves (l,j) e v <;> simp [h,read]

#print axioms suffix_row
end WTAP.Exec.Options
