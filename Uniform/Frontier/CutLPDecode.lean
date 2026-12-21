module

public import Uniform.Frontier.CutLP
public import Uniform.Frontier.HomCore
public import Uniform.Frontier.Interface

@[expose] public section


/-!
Project the homogeneous certificate to an optimal rational solution.
The upper-bound slacks exclude solutions at infinity. The lower bound
holds for all nonnegative real covers, even with entries above one.
-/
namespace WTAP.Frontier.CutLP
open WTAP.Time

variable {L E : Type} [Fintype L] [Fintype E] [DecidableEq L] [DecidableEq E]
  {P : L → Finset E} {C : L → ℕ} {w : Col L E → ℝ}

private def surplus (e : E) : Col L E := .inr (.inr (.inl e))
private def room (l : L) : Col L E := .inr (.inr (.inr (.inl l)))
private def residual (l : L) : Col L E := .inr (.inr (.inr (.inr (.inr l))))

private theorem primal (h : Hom.Normal (coeff P C) w) (e : E) :
    -w unit + ((∑ l, if e ∈ P l then w (link l) else 0) + -w (surplus e)) = 0 := by
  have a := h.2.2 (.inl e)
  simpa [Fintype.sum_sum_type, coeff, join, ite_mul, unit, link, surplus] using a

private theorem upper (h : Hom.Normal (coeff P C) w) (l : L) :
    -w unit + (w (link l) + w (room l)) = 0 := by
  have a := h.2.2 (.inr (.inl l))
  simpa [Fintype.sum_sum_type, coeff, join, ite_mul, unit, link, room] using a

private theorem dual (h : Hom.Normal (coeff P C) w) (l : L) :
    -(C l : ℝ) * w unit + ((∑ e, if e ∈ P l then w (price e) else 0) +
      w (residual l)) = 0 := by
  have a := h.2.2 (.inr (.inr (.inl l)))
  simpa [Fintype.sum_sum_type, coeff, join, ite_mul, unit, price, residual] using a

private theorem gap (h : Hom.Normal (coeff P C) w) :
    ∑ l, (C l : ℝ) * w (link l) = ∑ e, w (price e) := by
  have a := h.2.2 (.inr (.inr (.inr ())))
  simpa [Fintype.sum_sum_type, coeff, join, link, price, ← sub_eq_add_neg, sub_eq_zero] using a

theorem unit_pos (h : Hom.Normal (coeff P C) w) : 0 < w unit := by
  by_contra! hle
  have ht := le_antisymm hle (h.1 unit)
  have hx (l : L) : w (link l) = 0 := by
    linarith [upper h l, h.1 (link l), h.1 (room l)]
  have hu (l : L) : w (room l) = 0 := by linarith [upper h l, hx l]
  have hs (e : E) : w (surplus e) = 0 := by
    simpa [ht, hx] using primal h e
  have hy (e : E) : w (price e) = 0 := by
    have hz : (∑ e, w (price e)) = 0 := by rw [← gap h]; simp [hx]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => h.1 (price e))).mp hz e
      (Finset.mem_univ _)
  have hv (l : L) : w (residual l) = 0 := by
    simpa [ht, hy] using dual h l
  have hw (i) : w i = 0 := by
    rcases i with ⟨⟩ | l | e | k | f | j
    · exact ht
    · exact hx l
    · exact hs e
    · exact hu k
    · exact hy f
    · exact hv j
  simpa [hw] using h.2.1

private theorem weak (h : Hom.Normal (coeff P C) w) (z : L → ℝ) (hz : Cut P z) :
    (∑ l, (C l : ℝ) * w (link l)) ≤ (∑ l, (C l : ℝ) * z l) * w unit := by
  rw [gap h]
  calc
    _ ≤ ∑ e, load P z e * w (price e) :=
      Finset.sum_le_sum fun e _ => le_mul_of_one_le_left (h.1 _) (hz.2 e)
    _ = ∑ l, z l * ∑ e, if e ∈ P l then w (price e) else 0 := by
      classical
      simp only [load, Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, mul_zero, zero_mul]
      rw [Finset.sum_comm]
    _ ≤ ∑ l, z l * ((C l : ℝ) * w unit) := by
      apply Finset.sum_le_sum
      intro l _
      apply mul_le_mul_of_nonneg_left _ (hz.1 l)
      linarith [dual h l,h.1 (residual l)]
    _ = _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring

theorem decode (q : Col L E → ℚ) (h : Hom.Normal (coeff P C) (fun i => (q i : ℝ))) :
    let r := fun l => ((q (link l) / q unit : ℚ) : ℝ)
    Cut P r ∧ ∀ z, Cut P z → (∑ l, (C l : ℝ) * r l) ≤ ∑ l, (C l : ℝ) * z l := by
  have ht := unit_pos h
  simp only [Rat.cast_div]
  refine ⟨⟨fun l => div_nonneg (h.1 _) ht.le,fun e => ?_⟩,fun z hz => ?_⟩
  · have eq : load P (fun l => (q (link l) : ℝ) / (q unit : ℝ)) e =
        (∑ l, if e ∈ P l then (q (link l) : ℝ) else 0) / (q unit : ℝ) := by
      simp only [load, div_eq_mul_inv, Finset.sum_mul, ite_mul, zero_mul]
    rw [eq, le_div_iff₀ ht, one_mul]
    linarith [primal h e, h.1 (surplus e)]
  · simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ ht).mpr (weak h z hz)

#print axioms unit_pos
#print axioms decode
end WTAP.Frontier.CutLP
