module
public import Uniform.Frontier.BinarySliced

/-! # Convex potentials with a linear bonus

Write D for the negative derivative of the potential. We use only the
supporting-line property. The term μa in the minimum follows immediately
from this property and monotonicity of the envelope.

For the other term, fix the final birth mass u and the argument
t = Y(r) - μq. Eliminating q leaves a convex function of the source r
because μ ≥ k. The sign of a supporting slope determines which way to
move the source. Moving left ends at q = r. Moving right ends at q = 0
or at the target itself. Thus the proof needs only the two boundary
tests, even when the envelope has corners. -/
@[expose] public section
noncomputable section
namespace WTAP.BinaryEnvelope

theorem convexDrop {Y D W : ℝ → ℝ} {μ k : ℝ}
    (hμ : 0 < μ) (hk : k ≤ μ) (hk₀ : 0 ≤ k)
    (hc : Continuous Y) (hz : Y 0 = 1)
    (ht : ∀ r u, Y r - (u-r) * D r ≤ Y u)
    (h0 : ∀ r ∈ Set.Icc (0:ℝ) 1, Y r ≤ 1)
    (hW : Monotone W)
    (hder : ∀ r ∈ Set.Icc (0:ℝ) 1, D r ≤ W (max (Y r) 0))
    (hrate : ∀ r ∈ Set.Icc (0:ℝ) 1, D r ≤ μ + W (max (Y r - μ*r) 0))
    (hdiag : ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc r 1,
      Y r - Y u ≤ (u-r) * W (max (Y r - μ*r) 0) + k*r)
    {r q a : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r) (ha : 0 < a) (hu : r+a ≤ 1) :
    drop Y μ (k*q) r a ≤ a * W (max (Y r - μ*q) 0) := by
  let u := r + a
  let t := Y r - μ*q
  let w := W (max t 0)
  have hr : r ∈ Set.Icc (0:ℝ) 1 := ⟨hq.trans hqr,by linarith⟩
  have hru : r ≤ u := le_add_of_nonneg_right ha.le
  have hu' : u ≤ 1 := hu
  have hrt : Y r - μ*r ≤ t := sub_le_sub_left (mul_le_mul_of_nonneg_left hqr hμ.le) _
  have htr : t ≤ Y r := sub_le_self _ (mul_nonneg hμ.le hq)
  -- A bound at s suffices if the supporting line rises from r to s.
  have slide (s : ℝ) (hs : 0 ≤ (s-r) * (μ*w - (μ-k)*D r))
      (hb : μ*(Y s - Y u - (u-s)*w) ≤ k*(Y s-t)) :
      Y r - Y u - k*q ≤ a*w := by
    apply le_of_mul_le_mul_left _ hμ
    have hh := mul_le_mul_of_nonneg_left (ht r s) (sub_nonneg.mpr hk)
    dsimp only [u,t] at hb
    linarith only [hs,hb,hh]
  unfold drop
  have hrm := hW (max_le_max hrt (le_refl 0))
  have hrb := mul_le_mul_of_nonneg_left ((hrate r hr).trans
    (add_le_add_right hrm μ)) ha.le
  have hh := ht r u
  have rate : Y r - Y (r+a) - μ*a ≤ a*w := by
    dsimp only [u] at hh
    change a * D r ≤ a * (μ + w) at hrb
    linarith only [hh,hrb]
  have bonus : Y r - Y u - k*q ≤ a*w := by
    rcases le_total (μ*w - (μ-k)*D r) 0 with hneg|hpos
    · obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hr.1
        ((hc.sub (continuous_const.mul continuous_id)).continuousOn)
        (show t ∈ Set.Icc (Y r - μ*r) (Y 0 - μ*0) from
          ⟨hrt,by rw [mul_zero,sub_zero,hz]; exact htr.trans (h0 r hr)⟩)
      change Y s - μ*s = t at he
      apply slide s (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hs.2) hneg)
      have hd := hdiag s ⟨hs.1,hs.2.trans hr.2⟩ u ⟨hs.2.trans hru,hu'⟩
      rw [he] at hd
      have hh' : Y s - Y u - (u-s)*w ≤ k*s := by
        change Y s - Y u ≤ (u-s)*w + k*s at hd
        linarith only [hd]
      rw [show Y s - t = μ*s by linarith only [he], mul_left_comm k]
      exact mul_le_mul_of_nonneg_left hh' hμ.le
    · rcases le_total t (Y u) with heu | heu
      · apply slide u (mul_nonneg (sub_nonneg.mpr hru) hpos)
        simpa using mul_nonneg hk₀ (sub_nonneg.mpr heu)
      obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hru hc.continuousOn ⟨heu,htr⟩
      apply slide s (mul_nonneg (sub_nonneg.mpr hs.1) hpos)
      have hd := hder s ⟨hr.1.trans hs.1,hs.2.trans hu'⟩
      rw [he] at hd
      have hle : (u-s)*D s ≤ (u-s)*w := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hs.2)
      rw [show Y s-t=0 from sub_eq_zero.mpr he,mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hμ.le (by linarith only [hle,ht s u])
  rcases le_total (μ*a) (k*q) with h|h
  · rw [min_eq_left h]; exact rate
  · rw [min_eq_right h]; exact bonus

end WTAP.BinaryEnvelope
end
