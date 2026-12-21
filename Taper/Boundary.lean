module

public import Taper.Mix
public import Uniform.Frontier.BinarySlices

@[expose] public section

/-!
# Interpolation across one interval of activation mass

Hold the argument t of the envelope fixed. In the coordinates (q,t), the
source threshold t + μq and the bonus are affine functions of q. The graph
of Y(q) − μq lies below its chord. We may therefore test the two vertical
sides and that chord, then interpolate horizontally up to the intersection
with the chord or the right side.
-/

noncomputable section
namespace WTAP.Taper

variable {Y V : ℝ → ℝ} {μ q₀ q₁ P₀ P₁ : ℝ}

private theorem mix_start (θ β a b : ℝ) :
    mix θ a (mix β a b) = mix (θ*β) a b := by
  unfold mix
  ring

private theorem mix_shift (t μ θ a b : ℝ) :
    mix θ (t+μ*a) (t+μ*b) = t+μ*mix θ a b := by
  unfold mix
  ring

private theorem mix_upper {a b θ : ℝ} (ha : a ≤ 1) (hb : b ≤ 1)
    (hθ : θ ∈ Set.Icc (0:ℝ) 1) : mix θ a b ≤ 1 := by
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ.2),
    mul_le_mul_of_nonneg_left hb hθ.1]

/-- At fixed t, the chord may truncate the interval of horizontal
interpolation. No regularity of the rate function V is required. -/
theorem boundary_good
    (hc : ContinuousOn Y (Set.Icc (0:ℝ) 1)) (hcv : ConvexOn ℝ (Set.Icc (0:ℝ) 1) Y)
    (hz : Y 0 = 1) (hy₀ : Y q₀ ≤ 1) (hy₁ : Y q₁ ≤ 1)
    (hL : ∀ t, t+μ*q₀ ≤ Y q₀ → Good Y (t+μ*q₀) (V t) P₀)
    (hR : ∀ t, t+μ*q₁ ≤ Y q₁ → Good Y (t+μ*q₁) (V t) P₁)
    (hS : ∀ θ ∈ Set.Icc (0:ℝ) 1, Good Y (mix θ (Y q₀) (Y q₁))
      (V (mix θ (Y q₀-μ*q₀) (Y q₁-μ*q₁))) (mix θ P₀ P₁))
    {θ t : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) 1) (hv : 0 ≤ V t)
    (ht₀ : t+μ*q₀ ≤ Y q₀) (ht : t ≤ mix θ (Y q₀-μ*q₀) (Y q₁-μ*q₁)) :
    Good Y (t+μ*mix θ q₀ q₁) (V t) (mix θ P₀ P₁) := by
  have left := hL t ht₀
  rcases le_or_gt (t+μ*q₁) (Y q₁) with h|h
  · rw [← mix_shift]
    exact left.mixS (hR t h) hc hcv hz (ht₀.trans hy₀) (h.trans hy₁) hv hθ
  let z := fun a => mix a (Y q₀-μ*q₀) (Y q₁-μ*q₁)
  have he : z 1 ≤ t := by simp only [z,mix]; linarith only [h]
  have cont : Continuous z :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  obtain ⟨β,hβ,eq⟩ := intermediate_value_Icc' hθ.2 cont.continuousOn ⟨he,ht⟩
  have hb : β ∈ Set.Icc (0:ℝ) 1 := ⟨hθ.1.trans hβ.1,hβ.2⟩
  have bj : mix β (Y q₀) (Y q₁) = t + μ*mix β q₀ q₁ := by
    unfold z mix at eq
    unfold mix
    linarith only [eq]
  have right := hS β hb
  change mix β (Y q₀-μ*q₀) (Y q₁-μ*q₁) = t at eq
  rw [eq,bj] at right
  have ub := mix_upper hy₀ hy₁ hb
  rw [bj] at ub
  rcases hb.1.eq_or_lt with heq|hp
  · have hzero : θ = 0 := by linarith only [hθ.1,hβ.1,heq]
    simpa only [hzero,mix,sub_zero,one_mul,zero_mul,add_zero] using left
  have hw : θ/β ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hθ.1 hp.le,(div_le_one hp).mpr hβ.1⟩
  have hmix := left.mixS right hc hcv hz (ht₀.trans hy₀) ub hv hw
  rwa [mix_shift,mix_start,mix_start,div_mul_cancel₀ _ hp.ne'] at hmix

/-- The two vertical tests and the upper chord imply the bonus inequality
for all real sources and targets on the activation interval. -/
theorem boundary
    (hc : ContinuousOn Y (Set.Icc (0:ℝ) 1)) (hcv : ConvexOn ℝ (Set.Icc (0:ℝ) 1) Y)
    (hz : Y 0 = 1) (hm : AntitoneOn Y (Set.Icc (0:ℝ) 1))
    (hμ : 0 < μ) (hv : ∀ t, 0 ≤ V t) (h₀ : 0 ≤ q₀) (h₀₁ : q₀ < q₁) (h₁ : q₁ ≤ 1)
    (hL : ∀ t, t+μ*q₀ ≤ Y q₀ → Good Y (t+μ*q₀) (V t) P₀)
    (hR : ∀ t, t+μ*q₁ ≤ Y q₁ → Good Y (t+μ*q₁) (V t) P₁)
    (hS : ∀ θ ∈ Set.Icc (0:ℝ) 1, Good Y (mix θ (Y q₀) (Y q₁))
      (V (mix θ (Y q₀-μ*q₀) (Y q₁-μ*q₁))) (mix θ P₀ P₁))
    {θ r u : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) 1)
    (hqr : mix θ q₀ q₁ ≤ r) (hu : u ∈ Set.Icc r 1) :
    Y r - Y u ≤ (u-r)*V (Y r-μ*mix θ q₀ q₁) + mix θ P₀ P₁ := by
  have hq₀ : q₀ ∈ Set.Icc (0:ℝ) 1 := ⟨h₀,h₀₁.le.trans h₁⟩
  have hq₁ : q₁ ∈ Set.Icc (0:ℝ) 1 := ⟨h₀.trans h₀₁.le,h₁⟩
  have hlo : q₀ ≤ mix θ q₀ q₁ := by
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left h₀₁.le hθ.1]
  have hq : mix θ q₀ q₁ ∈ Set.Icc (0:ℝ) 1 := ⟨h₀.trans hlo, mix_upper hq₀.2 h₁ hθ⟩
  have hr : r ∈ Set.Icc (0:ℝ) 1 := ⟨hq.1.trans hqr, hu.1.trans hu.2⟩
  have hy₀ := (hm (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩) hq₀ h₀).trans hz.le
  let t := Y r - μ*mix θ q₀ q₁
  have ht₀ : t+μ*q₀ ≤ Y q₀ := by
    unfold t
    linarith only [hm hq₀ hr (hlo.trans hqr), mul_le_mul_of_nonneg_left hlo hμ.le]
  have ht : t ≤ mix θ (Y q₀-μ*q₀) (Y q₁-μ*q₁) := by
    have hc' := hcv.2 hq₀ hq₁ (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
    simp only [smul_eq_mul] at hc'
    have h := hm hq hr hqr
    unfold t mix
    unfold mix at h
    linarith only [hc',h]
  have hg := boundary_good hc hcv hz hy₀ ((hm hq₀ hq₁ h₀₁.le).trans hy₀)
    hL hR hS hθ (hv t) ht₀ ht
  exact hg.2 r hr u hu (by unfold t; rw [sub_add_cancel])

end WTAP.Taper
end

#print axioms WTAP.Taper.boundary
