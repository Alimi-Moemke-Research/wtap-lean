module

public import Uniform.Frontier.CostInput

@[expose] public section


/-!
The objective estimates of WTAP.Model. A positive atom with cost at
most the mean exists also when that mean is zero.
-/
namespace WTAP
open Finset
open scoped Classical
variable {L : Type} [Fintype L]

theorem Law.cost_identity (D : Law L) (c : L → ℝ) :
    ∑ s, D.p s * (∑ l ∈ s, c l) = ∑ l, c l * D.marg l := by
  simp only [Law.marg, mul_sum]
  rw [sum_comm (s := (univ : Finset L)) (t := (univ : Finset (Finset L)))]
  apply sum_congr rfl
  intro s _
  conv_lhs => rw [← univ_inter s, ← sum_ite_mem]
  apply sum_congr rfl
  intro l _
  simp only [univ_inter]
  split <;> ring


/-- The cheapest positive entry is valid even if the LP optimum is zero. -/
theorem Law.some_le_mean (D : Law L) (cost : Finset L → ℝ) :
    ∃ s, 0 < D.p s ∧ cost s ≤ ∑ t, D.p t * cost t := by
  let a := ∑ t, D.p t * cost t
  by_contra! h
  have hpos : ∃ t, 0 < D.p t := by
    by_contra! hzero
    have := sum_nonpos (s := univ) (f := D.p) (fun t _ => hzero t)
    rw [D.total] at this
    norm_num at this
  obtain ⟨t, ht⟩ := hpos
  have lt : ∑ s, D.p s * a < ∑ s, D.p s * cost s := by
    apply sum_lt_sum
    · intro s _
      rcases (D.nonneg s).eq_or_lt with hz|hh
      · simp [← hz]
      · exact (mul_lt_mul_of_pos_left (h s hh) hh).le
    · exact ⟨t, mem_univ _, mul_lt_mul_of_pos_left (h t ht) ht⟩
  rw [← sum_mul, D.total, one_mul] at lt
  exact (lt_irrefl a) lt

#print axioms Law.cost_identity
#print axioms Law.some_le_mean
end WTAP
