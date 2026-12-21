module

public import Taper.Spec
public import Taper.Price

@[expose] public section

/-! The integer envelope grid includes an initial interval for all
nonpositive arguments. On each later interval the shifted coordinates
map to one ordinary cell of the envelope. -/

noncomputable section
namespace WTAP.Taper

open BinaryEnvelope BinaryEnvelope.Packed

private theorem next_tick (d : Params) (j : ℕ) :
    tick d (j+1) = shift d + j*d.C*d.M := by
  simp [tick]

private theorem arg_step {d : Params} (hd : Base d) (i : ℕ) (t : ℝ) :
    arg d (mix t (tick d (i+1)) (tick d (i+1+1))) * d.W = (i:ℝ) + t := by
  have hc : 0 < (d.C:ℝ) := Nat.cast_pos.mpr hd.hc
  have hm : 0 < (d.M:ℝ) := Nat.cast_pos.mpr hd.hm
  have hw : 0 < (d.W:ℝ) := Nat.cast_pos.mpr hd.hw
  rw [arg,mix,next_tick,next_tick]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  field_simp
  ring

theorem env_eq_mix {d : Params} {w j : Nat} {t : ℝ}
    (hd : Base d) (hw : knot w 0 = 0) (hj : j ≤ d.W) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    env d w (arg d (mix t (tick d j) (tick d (j+1)))) =
      mix t (wage w j/d.C) (wage w (j+1)/d.C) := by
  cases j with
  | zero =>
    have hn : arg d (mix t (tick d 0) (tick d (0+1))) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      rw [mix,next_tick]
      simp only [show tick d 0 = 0 by rfl,Nat.zero_mul,Nat.add_zero,
        Nat.cast_zero,mul_zero,zero_add]
      exact sub_nonpos.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) ht.2)
    have h0 := grid_knot hd.hw d.C w (Nat.zero_le d.W)
    simp only [hw,Nat.cast_zero,zero_div] at h0
    rw [env,max_eq_right hn,h0]
    simp [wage,hw,mix]
  | succ i =>
    have hi : i < d.W := hj
    have ex := arg_step hd i t
    have hn : 0 ≤ arg d (mix t (tick d (i+1)) (tick d (i+1+1))) := by
      have hh := Nat.cast_pos (α := ℝ) |>.mpr hd.hw
      apply nonneg_of_mul_nonneg_left _ hh
      rw [ex]
      exact add_nonneg (Nat.cast_nonneg _) ht.1
    rw [env,max_eq_left hn,interp_cell hd.hw _ _ hi ht.1 ht.2 ex,
      entry_knot _ _ hi.le,entry_knot _ _ hi]
    simp only [wage,Nat.add_sub_cancel,mix]

end WTAP.Taper
end

#print axioms WTAP.Taper.env_eq_mix
