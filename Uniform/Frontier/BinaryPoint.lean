module

public import Uniform.Frontier.BinaryEval

@[expose] public section


/-!
Exact integer queries for one source and one activation mass. Both
alternatives in the bonus are tested. Each is a single affine lower
bound on a suffix of the common potential table.
-/
namespace WTAP.BinaryEnvelope

private theorem arg_bound (d : Data) (i : ℕ) (x t : ℤ)
    (hc : 0 < d.C) (hμ : 0 < d.μ) (ht : 0 < t) (hx : 0 ≤ x)
    (hu : entry d.C d.y (i+1) ≤ 1) : d.arg i x t ≤ t * d.C := by
  have hc' : (0:ℝ) < d.C := by exact_mod_cast hc
  have hz : d.y[i+1]?.getD 0 ≤ (d.C:ℤ) := by
    unfold entry at hu
    have hh := (div_le_iff₀ hc').mp hu
    rw [one_mul] at hh
    exact_mod_cast hh
  exact max_le ((sub_le_self _ (mul_nonneg hμ.le hx)).trans
    (mul_le_mul_of_nonneg_left hz ht.le)) (mul_nonneg ht.le (Int.natCast_nonneg _))

private theorem arg_spec (d : Data) (i : ℕ) (x t : ℤ)
    (hc : 0 < d.C) (ht : 0 < t) :
    (d.arg i x t : ℝ) / ((t * d.C : ℤ) : ℝ) =
    max (entry d.C d.y (i+1) - (d.μ:ℝ)/d.C*((x:ℝ)/t)) 0 := by
  have hc' : (0:ℝ) < d.C := by exact_mod_cast hc
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  simp only [Data.arg, entry, Int.cast_max, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_zero]
  rw [div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr (mul_pos ht' hc').le), zero_mul, ← div_eq_mul_inv]
  congr 1
  field_simp

set_option maxHeartbeats 800000 in
theorem Data.point (d : Data) (b : ℕ) (s : Bool) (i j : ℕ) (x t : ℤ)
    (hn : 0 < d.N) (hm : 0 < d.M) (hw : 0 < d.W) (hc : 0 < d.C) (hμ : 0 < d.μ)
    (hu : entry d.C d.y (i+1) ≤ 1) (ht : 0 < t) (hx : 0 ≤ x) (hxt : x ≤ t)
    (hp : d.intercept i t (d.slope b s i x t) (d.constant b s x t) ≤
      d.scale t * d.y[j]?.getD 0 + (j:ℤ) * d.slope b s i x t)
    (hcapped : d.intercept i t (d.slope b s i x t + d.μ*(t*d.C)) 0 ≤
      d.scale t * d.y[j]?.getD 0 + (j:ℤ) * (d.slope b s i x t + d.μ*(t*d.C))) :
    entry d.C d.y i - entry d.C d.y j ≤
      ((j:ℝ)-(i:ℝ))/d.N * interpolate d.W d.C (d.env b s)
        (max (entry d.C d.y (i+1) - ((d.μ : ℝ)/d.C)*((x:ℝ)/t)) 0) +
      min (((d.μ : ℝ)/d.C) * (((j:ℝ)-(i:ℝ))/d.N)) (interpolate d.M d.C (d.pay b s) ((x:ℝ)/t)) := by
  have htc : 0 < t * (d.C:ℤ) := mul_pos ht (by exact_mod_cast hc)
  have he := evalNum_div (x := d.arg i x t) (d.env b s) hw hc htc (le_max_right _ _)
    (arg_bound d i x t hc hμ ht hx hu)
  rw [arg_spec d i x t hc ht] at he
  rw [← he, ← evalNum_div (d.pay b s) hm hc ht hx hxt, ← min_add_add_left]
  have hp' := (Int.cast_le (R := ℝ)).mpr hp
  have hh' := (Int.cast_le (R := ℝ)).mpr hcapped
  simp only [intercept, scale, constant, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
    sub_zero] at hp' hh' ⊢
  have hn' : (0:ℝ) < d.N := by exact_mod_cast hn
  have hc' : (0:ℝ) < d.C := by exact_mod_cast hc
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  unfold entry
  change _ ≤ min (_ * ((d.slope b s i x t : ℝ) / _) + _) (_ * ((d.slope b s i x t : ℝ) / _) + _)
  apply le_min
  · field_simp
    linarith only [hh']
  · field_simp
    linarith only [hp']

#print axioms Data.point
end WTAP.BinaryEnvelope
