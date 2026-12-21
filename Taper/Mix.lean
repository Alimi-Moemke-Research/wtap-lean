module

public import Uniform.Frontier.BinarySliced

@[expose] public section

/-!
# Interpolating bounds on the drop of a convex potential

The source and target need not be grid points. The permitted bonus depends
convexly on the threshold for the source and, separately, on the coefficient
of the distance to the target. Four corner bounds therefore give a test
along the diagonal of a rectangle.
-/

noncomputable section
namespace WTAP.Taper

def mix (t a b : ℝ) : ℝ := (1-t)*a + t*b

/-- A bonus p suffices at rate v for all sources whose potential is at most s. -/
def Good (Y : ℝ → ℝ) (s v p : ℝ) : Prop :=
  0 ≤ p ∧ ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc r 1,
    Y r ≤ s → Y r - Y u ≤ (u-r)*v+p

variable {Y : ℝ → ℝ} {s v p t s₀ s₁ v₀ v₁ p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ : ℝ}

theorem mix_nonneg (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ p₀) (hb : 0 ≤ p₁) :
    0 ≤ mix t p₀ p₁ :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 hb)

theorem Good.monoP (h : Good Y s v p₀) (hp : p₀ ≤ p₁) : Good Y s v p₁ :=
  ⟨h.1.trans hp, fun r hr u hu hy => (h.2 r hr u hu hy).trans (add_le_add_right hp _)⟩

theorem Good.monoS (h : Good Y s₁ v p) (hs : s₀ ≤ s₁) : Good Y s₀ v p :=
  ⟨h.1, fun r hr u hu hy => h.2 r hr u hu (hy.trans hs)⟩

theorem Good.monoV (h : Good Y s v₀ p) (hv : v₀ ≤ v₁) : Good Y s v₁ p := by
  refine ⟨h.1,fun r hr u hu hy => (h.2 r hr u hu hy).trans ?_⟩
  exact add_le_add_left (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hu.1)) _

/-- At fixed threshold the claim follows from linearity in the rate and bonus. -/
theorem Good.mixV (h₀ : Good Y s v₀ p₀) (h₁ : Good Y s v₁ p₁)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : Good Y s (mix t v₀ v₁) (mix t p₀ p₁) := by
  refine ⟨mix_nonneg ht h₀.1 h₁.1, ?_⟩
  intro r hr u hu hy
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left (h₀.2 r hr u hu hy) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (h₁.2 r hr u hu hy) ht.1]

/-- At a given target one can reach the source threshold or use the target
itself if its value is already larger. This allows thresholds below Y 1. -/
private theorem Good.source (h : Good Y s v p)
    (hc : ContinuousOn Y (Set.Icc (0:ℝ) 1)) (hz : Y 0 = 1) (hs : s ≤ 1)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ∃ x ∈ Set.Icc (0:ℝ) u, s ≤ Y x ∧ Y x - Y u ≤ (u-x)*v+p := by
  rcases le_total s (Y u) with hle|hge
  · exact ⟨u,⟨hu.1,le_rfl⟩,hle,by simpa using h.1⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hu.1
    (hc.mono (Set.Icc_subset_Icc le_rfl hu.2)) ⟨hge,hs.trans hz.ge⟩
  exact ⟨x,hx,he.ge,h.2 x ⟨hx.1,hx.2.trans hu.2⟩ u ⟨hx.2,hu.2⟩ he.le⟩

/-- Any affine upper bound on the endpoint values of a convex potential
continues to hold between the endpoints. -/
theorem inside (hcv : ConvexOn ℝ (Set.Icc (0:ℝ) 1) Y)
    {x r u : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r) (hru : r ≤ u) (hu : u ≤ 1)
    (hp : 0 ≤ p) (h : Y x - Y u ≤ (u-x)*v+p) :
    Y r - Y u ≤ (u-r)*v+p := by
  rcases (hxr.trans hru).eq_or_lt with he|hl
  · rw [show r = u by linarith only [he,hxr,hru]]
    simpa using hp
  let a := (r-x)/(u-x)
  have he : a*(u-x) = r-x := div_mul_cancel₀ _ (sub_pos.mpr hl).ne'
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hxr) (sub_nonneg.mpr hl.le)
  have hb : a ≤ 1 := (div_le_one (sub_pos.mpr hl)).mpr (sub_le_sub_right hru x)
  have hc := hcv.2 (show x ∈ Set.Icc (0:ℝ) 1 from ⟨hx,hl.le.trans hu⟩)
    (show u ∈ Set.Icc (0:ℝ) 1 from ⟨hx.trans hl.le,hu⟩)
    (sub_nonneg.mpr hb) ha (by ring)
  simp only [smul_eq_mul] at hc
  rw [show (1-a)*x+a*u = r by linarith only [he]] at hc
  linarith only [hc,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hb),
    congrArg (· * v) he,mul_nonneg ha hp]

/-- At fixed nonnegative rate, interpolate two source thresholds and their
bonuses. No monotonicity of the potential is needed. -/
theorem Good.mixS (h₀ : Good Y s₀ v p₀) (h₁ : Good Y s₁ v p₁)
    (hc : ContinuousOn Y (Set.Icc (0:ℝ) 1)) (hcv : ConvexOn ℝ (Set.Icc (0:ℝ) 1) Y)
    (hz : Y 0 = 1) (hs₀ : s₀ ≤ 1) (hs₁ : s₁ ≤ 1) (hv : 0 ≤ v)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : Good Y (mix t s₀ s₁) v (mix t p₀ p₁) := by
  have hp := mix_nonneg ht h₀.1 h₁.1
  refine ⟨hp,?_⟩
  intro r hr u hu hy
  have hu' : u ∈ Set.Icc (0:ℝ) 1 := ⟨hr.1.trans hu.1,hu.2⟩
  obtain ⟨x,hx,sx,dx⟩ := h₀.source hc hz hs₀ hu'
  obtain ⟨y,hy',sy,dy⟩ := h₁.source hc hz hs₁ hu'
  have ht' := sub_nonneg.mpr ht.2
  have hD : mix t (Y x) (Y y) - Y u ≤ (u-mix t x y)*v + mix t p₀ p₁ := by
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left dx ht',mul_le_mul_of_nonneg_left dy ht.1]
  rcases le_total r (mix t x y) with hl|hg
  · have hh : mix t s₀ s₁ ≤ mix t (Y x) (Y y) := add_le_add
      (mul_le_mul_of_nonneg_left sx ht') (mul_le_mul_of_nonneg_left sy ht.1)
    linarith only [hy,hh,hD,mul_le_mul_of_nonneg_right hl hv]
  · have hh : Y (mix t x y) ≤ mix t (Y x) (Y y) := by
      simpa only [smul_eq_mul,mix] using hcv.2
        (show x ∈ Set.Icc (0:ℝ) 1 from ⟨hx.1,hx.2.trans hu.2⟩)
        (show y ∈ Set.Icc (0:ℝ) 1 from ⟨hy'.1,hy'.2.trans hu.2⟩) ht' ht.1 (by ring)
    exact inside hcv (mix_nonneg ht hx.1 hy'.1) hg hu.1 hu.2 hp
      ((sub_le_sub_right hh _).trans hD)

/-- Bilinear interpolation along the diagonal uses only the sum of the
two off-diagonal bonuses. -/
theorem Good.mixSV (h₀₀ : Good Y s₀ v₀ p₀₀) (h₀₁ : Good Y s₀ v₁ p₀₁)
    (h₁₀ : Good Y s₁ v₀ p₁₀) (h₁₁ : Good Y s₁ v₁ p₁₁)
    (hc : ContinuousOn Y (Set.Icc (0:ℝ) 1)) (hcv : ConvexOn ℝ (Set.Icc (0:ℝ) 1) Y)
    (hz : Y 0 = 1) (hs₀ : s₀ ≤ 1) (hs₁ : s₁ ≤ 1) (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hp₀ : p₀₀ ≤ p₀) (hp₁ : p₁₁ ≤ p₁)
    (hcross : p₀₁+p₁₀ ≤ p₀+p₁) :
    Good Y (mix t s₀ s₁) (mix t v₀ v₁) (mix t p₀ p₁) := by
  have h₀ := h₀₀.mixS h₁₀ hc hcv hz hs₀ hs₁ hv₀ ht
  have h₁ := h₀₁.mixS h₁₁ hc hcv hz hs₀ hs₁ hv₁ ht
  apply (h₀.mixV h₁ ht).monoP
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left hp₀ (sq_nonneg (1-t)),
    mul_le_mul_of_nonneg_left hp₁ (sq_nonneg t),
    mul_le_mul_of_nonneg_left hcross (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]

end WTAP.Taper
end
