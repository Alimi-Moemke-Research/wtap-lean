module

public import Uniform.Frontier.BinaryMesh

@[expose] public section


/-! Order and continuity of the interpolants on the closed unit interval. -/
namespace WTAP.BinaryEnvelope
open WTAP.Grid
variable {n C : ℕ} {v : Array ℤ}

private theorem monotone_grid {z : ℕ → ℝ} (hn : 0 < n)
    (h : ∀ i, i < n → z i ≤ z (i+1)) :
    MonotoneOn (interpolant n z) (Set.Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  have hi := cell_lt hn x
  have hj := cell_lt hn y
  unfold interpolant
  rcases (cell_mono n hxy).eq_or_lt with he|hlt
  · have hw : weight n x ≤ weight n y := by
      rw [weight, weight, he]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _)) _
    rw [he]
    linarith only [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr (h _ hj))]
  · have hm : ∀ j, cell n x + 1 ≤ j → j ≤ n → z (cell n x + 1) ≤ z j := by
      intro j hle
      induction hle with
      | refl => exact fun _ => le_rfl
      | step hle ih => exact fun hj' => (ih (by omega)).trans (h _ hj')
    refine le_trans ?_ ((hm _ hlt hj.le).trans ?_)
    · linarith only [mul_nonneg (sub_nonneg.mpr (weight_le_one hn hx.2))
        (sub_nonneg.mpr (h _ hi))]
    · linarith only [mul_nonneg (weight_nonneg n hy.1) (sub_nonneg.mpr (h _ hj))]

theorem interp_mono (hn : 0 < n) (h : ∀ i, i < n → entry C v i ≤ entry C v (i+1)) :
    MonotoneOn (interpolate n C v) (Set.Icc (0:ℝ) 1) :=
  monotone_grid hn h

theorem interp_anti (hn : 0 < n) (h : ∀ i, i < n → entry C v (i+1) ≤ entry C v i) :
    AntitoneOn (interpolate n C v) (Set.Icc (0:ℝ) 1) := by
  have hm := monotone_grid (z := fun i => -entry C v i) hn
    (fun i hi => neg_le_neg (h i hi))
  intro x hx y hy hxy
  simpa only [interpolate, interpolant, mul_neg, ← neg_add, neg_le_neg_iff] using hm hx hy hxy

theorem interp_cont (hn : 0 < n) (C : ℕ) (v : Array ℤ) :
    ContinuousOn (interpolate n C v) (Set.Icc (0:ℝ) 1) := by
  have hpos : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hc : ∀ j, j ≤ n → ContinuousOn (interpolate n C v) (Set.Icc 0 (point n j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [point]
    | succ i ih =>
      intro hi
      obtain ⟨a,b,h⟩ := interp_affine hn C v i hi
      rw [← Set.Icc_union_Icc_eq_Icc (point_nonneg n i) (point_mono n (Nat.le_succ i))]
      refine (ih (by omega)).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
      refine ((continuous_const.mul continuous_id).add continuous_const :
        Continuous (fun x : ℝ => a*x+b)).continuousOn.congr ?_
      intro x hx
      exact h x ((div_le_iff₀ hpos).mp hx.1) (by simpa using (le_div_iff₀ hpos).mp hx.2)
  simpa [point, hpos.ne'] using hc n le_rfl

end WTAP.BinaryEnvelope

#print axioms WTAP.BinaryEnvelope.interp_mono
#print axioms WTAP.BinaryEnvelope.interp_anti
#print axioms WTAP.BinaryEnvelope.interp_cont
