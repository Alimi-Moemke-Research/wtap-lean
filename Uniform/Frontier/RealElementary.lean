module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
The scalar part of the elementary rounding bound in §§4.3–4.5.
Every decimal denotes a real rational constant. We multiply through
by the batch size before bounding the bonus, so the proof also covers
zero-size batches without a division convention.
-/

noncomputable section

namespace WTAP.Elementary

/-- Guaranteed decrease per unit of mass born at the current stage.
Use this formula also for negative arguments of the target. -/
def W (x : ℝ) : ℝ :=
  max (0.606 - 2 / 3 * (1 - x))
    (min (2 / 3 * x) (0.0455 + 0.515 * x))

/-- The target as a function of cumulative births, before subtracting
the activation term. -/
def Y (r : ℝ) : ℝ := 1 - 0.606 * r + 0.202 * r ^ 2

/-- The target at equal cumulative birth and activation mass. -/
def Z (q : ℝ) : ℝ := Y q - 0.646 * q

theorem W_marked (x : ℝ) :
    W x = 0.515 * x + (2 / 3 - 0.515) * max (min x 0.30) (x - 0.40) := by
  have hm : (0 : ℝ) ≤ 2 / 3 - 0.515 := by norm_num
  rw [mul_max_of_nonneg _ _ hm, mul_min_of_nonneg _ _ hm, add_max, add_min, W,
    max_comm (0.606 - 2 / 3 * (1 - x))]
  congr 1
  · congr 1 <;> ring
  · ring

/-- The marked portion of a deficit contains a prefix and misses at most
the total unmarked mass. -/
theorem marked_gain (x m : ℝ) (hp : min x 0.30 ≤ m) (hu : x - 0.40 ≤ m) :
    W x ≤ 2 / 3 * m + 0.515 * (x - m) := by
  rw [W_marked]
  have h := mul_le_mul_of_nonneg_left (max_le hp hu)
    (show (0 : ℝ) ≤ 2 / 3 - 0.515 by norm_num)
  linarith only [h]

theorem W_mono : Monotone W := by
  intro x y hxy
  unfold W
  exact max_le_max (by linarith) (min_le_min (by linarith) (by linarith))

theorem W_slope {x y : ℝ} (hxy : x ≤ y) :
    W y - W x ≤ 2 / 3 * (y - x) := by
  apply sub_le_iff_le_add'.mpr
  rw [W, W, max_add, min_add]
  exact max_le_max (by linarith) (min_le_min (by linarith) (by linarith))

@[simp] theorem W_zero : W 0 = 0 := by norm_num [W, max_def, min_def]
@[simp] theorem W_one : W 1 = 0.606 := by norm_num [W, max_def, min_def]
@[simp] theorem Y_zero : Y 0 = 1 := by norm_num [Y]
@[simp] theorem Y_one : Y 1 = 0.646 - 0.05 := by norm_num [Y]
@[simp] theorem Z_one : Z 1 = -0.05 := by norm_num [Z, Y]
theorem factor : (0.606 : ℝ) + 2 * 0.646 = 1.898 := by norm_num

theorem gain_mono (a : ℝ) (ha : 0 ≤ a) : Monotone (fun x => a * W x) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (W_mono h) ha

theorem gain_slope (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) {x y : ℝ}
    (hxy : x ≤ y) : a * W y - a * W x ≤ y - x := by
  have h := mul_le_mul_of_nonneg_left (W_slope hxy) ha
  have h' := mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr hxy)
  linarith only [h, h', hxy]

theorem residual_mono (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Monotone (fun x => x - a * W x) := by
  intro x y hxy
  change x - a * W x ≤ y - a * W y
  linarith only [gain_slope a ha ha' hxy]

theorem residual_slope (a : ℝ) (ha : 0 ≤ a) {x y : ℝ} (hxy : x ≤ y) :
    (y - a * W y) - (x - a * W x) ≤ y - x := by
  have h : a * W x ≤ a * W y := gain_mono a ha hxy
  linarith only [h]

/-- At fixed activated mass it suffices to set the birth mass equal to it. -/
theorem diagonal (r q : ℝ) (hq : 0 ≤ q) (hqr : q ≤ r) (hr : r ≤ 1) :
    W (Z q) + 0.404 * q ≤ W (Y r - 0.646 * q) + 0.404 * r := by
  have hl : Y r - 0.646 * q ≤ Z q := by
    unfold Z Y
    nlinarith only [mul_nonneg (sub_nonneg.mpr hqr) (show 0 ≤ 3 - r - q by linarith)]
  have hu : Z q - (Y r - 0.646 * q) ≤ 0.606 * (r - q) := by
    unfold Z Y
    nlinarith only [mul_nonneg (sub_nonneg.mpr hqr) (show 0 ≤ r + q by linarith)]
  linarith only [W_slope hl, hu]

/-- Clearing the factor of the batch size in the two mean inequalities
leaves quadratic tests. The linear branch uses the square of 3a − 1. -/
theorem batch (a q : ℝ) (ha : 0 ≤ a) (hq : 0 ≤ q) (h : a + q ≤ 1) :
    a * max (0.2 * Real.sqrt q) (0.25 * q) ≤
      0.202 * a ^ 2 + min (0.646 * a) (0.05 * q) := by
  have ht : Real.sqrt q ≤ 1 := by
    nlinarith only [Real.sq_sqrt hq, h, ha, sq_nonneg (Real.sqrt q - 1)]
  rw [mul_max_of_nonneg _ _ ha, add_min]
  apply max_le
  · apply le_min
    · nlinarith only [mul_le_mul_of_nonneg_left ht ha, ha, sq_nonneg a]
    · nlinarith only [sq_nonneg (2 * a - Real.sqrt q), Real.sq_sqrt hq, sq_nonneg a]
  · apply le_min
    · have hq1 : q ≤ 1 := by linarith
      nlinarith only [mul_le_mul_of_nonneg_left hq1 ha, ha, sq_nonneg a]
    · rcases le_total (5 * a) 1 with hsmall | hlarge
      · nlinarith only [mul_le_mul_of_nonneg_right hsmall hq, sq_nonneg a]
      · nlinarith only [sq_nonneg (3 * a - 1), sq_nonneg a,
          mul_nonneg (sub_nonneg.mpr hlarge) (sub_nonneg.mpr h)]

/-- Use the right line up to the square-root breakpoint. -/
private theorem right_line (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    0.606 ≤ (0.606 - 2 / 3 * (1 - Z (t ^ 2))) + 0.404 * t ^ 2 + 0.2 * t := by
  have h₁ : 0 ≤ 1 - 2 * t := by linarith
  have h₂ : 0 ≤ 6 - t - 2 * t ^ 2 := by nlinarith
  unfold Z Y
  nlinarith only [mul_nonneg ht (mul_nonneg h₁ h₂), sq_nonneg t, sq_nonneg (t ^ 2)]

/-- The left line works for all real q when charged the linear allowance. -/
private theorem left_line (q : ℝ) :
    0.606 ≤ 2 / 3 * Z q + 0.404 * q + 0.25 * q := by
  unfold Z Y
  nlinarith only [sq_nonneg (404 * q - 271)]

/-- Expand the middle line about 1/2 and complete the square. -/
private theorem middle_line (t : ℝ) (ht : 1 / 2 ≤ t) :
    0.606 ≤ (0.0455 + 0.515 * Z (t ^ 2)) + 0.404 * t ^ 2 + 0.2 * t := by
  have hu : 0 ≤ t - 1 / 2 := sub_nonneg.mpr ht
  have hquad : 0 ≤ 208 * (t - 1 / 2) ^ 2 - 85 * (t - 1 / 2) + 11 := by
    nlinarith only [sq_nonneg (416 * (t - 1 / 2) - 85)]
  unfold Z Y
  nlinarith only [mul_nonneg hu hquad, sq_nonneg ((t - 1 / 2) ^ 2),
    sq_nonneg t, sq_nonneg (t ^ 2)]

theorem three_lines (q : ℝ) (hq : 0 ≤ q) :
    0.606 ≤ W (Z q) + 0.404 * q + max (0.2 * Real.sqrt q) (0.25 * q) := by
  rcases le_total (Real.sqrt q) (1 / 2) with hl | hr
  · have h := right_line _ (Real.sqrt_nonneg q) hl
    rw [Real.sq_sqrt hq] at h
    exact h.trans (add_le_add (add_le_add_left (le_max_left _ _) _) (le_max_left _ _))
  · have h := middle_line _ hr
    rw [Real.sq_sqrt hq] at h
    have hh := le_max_left (0.2 * Real.sqrt q) (0.25 * q)
    have hq' := le_max_right (0.2 * Real.sqrt q) (0.25 * q)
    unfold W
    apply le_trans _ (add_le_add_left (add_le_add_left (le_max_right _ _) _) _)
    rw [min_add, min_add]
    apply le_min
    · linarith only [left_line q, hq']
    · linarith only [h, hh]

/-- The exact one-step inequality for the elementary choice, with no
lower bound on a positive batch size. -/
theorem step (r q a : ℝ) (hq : 0 ≤ q) (hqr : q ≤ r) (ha : 0 ≤ a)
    (hra : r + a ≤ 1) :
    Y r - a * W (Y r - (0.646 : ℝ) * q) - min (0.646 * a) (0.05 * q) ≤ Y (r + a) := by
  have hdiag := diagonal r q hq hqr (by linarith)
  have hsum : 0.606 ≤ W (Y r - 0.646 * q) + 0.404 * r +
      max (0.2 * Real.sqrt q) (0.25 * q) := by
    linarith only [three_lines q hq, hdiag]
  have h := mul_le_mul_of_nonneg_left hsum ha
  have hb := batch a q ha hq (by linarith)
  have drop : Y r - Y (r + a) = a * (0.606 - 0.404 * r - 0.202 * a) := by
    unfold Y
    ring
  linarith only [h, hb, drop]

#print axioms marked_gain
#print axioms step
end WTAP.Elementary
