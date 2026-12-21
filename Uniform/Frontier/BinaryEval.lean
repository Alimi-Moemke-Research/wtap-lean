module

public import Uniform.Frontier.BinaryMesh
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-!
Integer evaluation of a piecewise linear table at a rational argument.
All knots share the same scale C. The numerator computed below uses the
denominator d of the argument as its only additional scale factor.
-/
namespace WTAP.BinaryEnvelope

/-- Euclidean division of the scaled abscissa supplies a mesh cell and
a coordinate inside it. -/
theorem eval_cell {n : ℕ} {x d : ℤ} (hn : 0 < n) (hd : 0 < d)
    (hx : 0 ≤ x) (hxd : x < d) :
    let a := (n : ℤ) * x
    let i := (a / d).toNat
    let r := a % d
    i < n ∧ 0 ≤ r ∧ r < d ∧ a = (i : ℤ) * d + r := by
  dsimp only
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  have hdiv := Int.ediv_nonneg (mul_nonneg hn'.le hx) hd.le
  refine ⟨(Int.toNat_lt hdiv).mpr
    (Int.ediv_lt_of_lt_mul hd (mul_lt_mul_of_pos_left hxd hn')),
    Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd, ?_⟩
  rw [Int.toNat_of_nonneg hdiv, mul_comm _ d, add_comm, Int.emod_add_mul_ediv]

/-- The integer calculation evaluates the real interpolant exactly,
including both endpoints of the unit interval. -/
theorem evalNum_spec {n C : ℕ} (v : Array ℤ) {x d : ℤ}
    (hn : 0 < n) (hC : 0 < C) (hd : 0 < d) (hx : 0 ≤ x) (hxd : x ≤ d) :
    (evalNum n v x d : ℝ) = (d : ℝ) * C * interpolate n C v (x / (d : ℝ)) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hc' : 0 < (C : ℝ) := by exact_mod_cast hC
  rcases hxd.eq_or_lt with rfl | h
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [div_self hd'.ne', ← div_self hn'.ne', interp_grid hn C v (le_refl n)]
    simp [evalNum, entry, Int.mul_ediv_cancel _ hd.ne']
    field_simp
  · let i := ((n : ℤ) * x / d).toNat
    let r := (n : ℤ) * x % d
    obtain ⟨hi,hr,hrd,he⟩ := eval_cell hn hd hx h
    have hr' : 0 ≤ (r : ℝ) := by exact_mod_cast hr
    have hrd' : (r : ℝ) ≤ d := by exact_mod_cast hrd.le
    have eq : (x : ℝ) / d * n = (i : ℝ) + (r : ℝ) / d := by
      have ex : (n : ℝ) * x = (i : ℝ) * d + (r : ℝ) := by exact_mod_cast he
      field_simp
      linarith only [ex]
    rw [interp_cell hn C v hi (div_nonneg hr' hd'.le)
      ((div_le_iff₀ hd').mpr (by simpa using hrd')) eq]
    change (((d - r) * v[i]?.getD 0 + r * v[i+1]?.getD 0 : ℤ) : ℝ) = _
    simp only [entry, Int.cast_add, Int.cast_mul, Int.cast_sub]
    field_simp
    ring

/-- The same identity with the integer scale on the left. -/
theorem evalNum_div {n C : ℕ} (v : Array ℤ) {x d : ℤ}
    (hn : 0 < n) (hC : 0 < C) (hd : 0 < d) (hx : 0 ≤ x) (hxd : x ≤ d) :
    (evalNum n v x d : ℝ) / (d * (C : ℝ)) = interpolate n C v (x / (d : ℝ)) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hc' : 0 < (C : ℝ) := by exact_mod_cast hC
  rw [evalNum_spec v hn hC hd hx hxd, mul_div_cancel_left₀ _ (mul_pos hd' hc').ne']

end WTAP.BinaryEnvelope

#print axioms WTAP.BinaryEnvelope.evalNum_spec
#print axioms WTAP.BinaryEnvelope.evalNum_div
