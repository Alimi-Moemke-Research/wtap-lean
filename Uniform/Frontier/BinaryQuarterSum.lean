module

public import Uniform.Frontier.BinaryBarrier

@[expose] public section


/-! A finite sum proof of the bound on time spent near level one.
The sum telescopes using differences of squared positive parts. -/
noncomputable section
namespace WTAP.BinaryEnvelope.Quarter
open Set

variable {G P Q d c : ℝ} {Y : ℝ → ℝ}

private def square (x : ℝ) := (max x 0)^2
private def area (P x : ℝ) := square x - square (x-P)

private theorem square_step (x : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    2*a*max x 0 ≤ square (x+a) - square x ∧
    square (x+a) - square x ≤ 2*a*max x 0 + a^2 := by
  unfold square
  rcases le_total 0 x with hx|hx
  · rw [max_eq_left hx,max_eq_left (add_nonneg hx ha)]
    constructor <;> linarith only [sq_nonneg a]
  · rw [max_eq_right hx]
    have hn := le_max_right (x+a) 0
    have hh := max_le (show x+a ≤ a by linarith) ha
    constructor <;> linarith only [sq_nonneg (max (x+a) 0),mul_self_le_mul_self hn hh]

private theorem area_step (hP : 0 ≤ P) (x : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    area P (x+a) - area P x ≤ 2*a*min P (max x 0) + a^2 := by
  have he : min P (max x 0) = max x 0 - max (x-P) 0 := by
    rcases le_total P x with h|h
    · rw [max_eq_left (hP.trans h),min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right (max_le h hP),max_eq_right (sub_nonpos.mpr h),sub_zero]
  unfold area
  rw [he,show x+a-P = x-P+a by ring]
  linarith only [(square_step x ha).2,(square_step (x-P) ha).1]

/-- A drop of h from 1-x costs time a. Apply the envelope bound
at x and charge the increase in the discrete area to this time. -/
private theorem step {x h a z : ℝ} (hG : 0 ≤ G) (hP : 0 ≤ P)
    (hQ : 0 ≤ Q) (hh : 0 ≤ h) (ha : 0 ≤ a) (hv : h ≤ a*(G-z))
    (hw : min P (max (G*x-d) 0) * (G-z) ≤ Q*z) :
    area P (G*(x+h)-d) - area P (G*x-d) + 2*G*Q*h ≤
      2*G*Q*G*a + (G*h)^2 := by
  have hm := le_min hP (le_max_right (G*x-d) 0)
  have he : h*min P (max (G*x-d) 0) + Q*h ≤ a*Q*G := by
    linarith only [mul_le_mul_of_nonneg_right hv hm,
      mul_le_mul_of_nonneg_left hw ha,mul_le_mul_of_nonneg_left hv hQ]
  have hi := area_step hP (G*x-d) (mul_nonneg hG hh)
  rw [show G*(x+h)-d = G*x-d+G*h by ring]
  linarith only [hi,mul_le_mul_of_nonneg_left he hG]

private def Speed (Y : ℝ → ℝ) (G c P Q d : ℝ) : Prop :=
  ∀ x h u v : ℝ, 0 ≤ x → 0 < h → x+h ≤ c →
    0 ≤ u → u ≤ v → v ≤ 1 → Y u = 1-x → Y v = 1-(x+h) →
      ∃ z : ℝ, h ≤ (v-u)*(G-z) ∧ min P (max (G*x-d) 0) * (G-z) ≤ Q*z

private theorem mesh_sum (hG : 0 ≤ G) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hd : 0 ≤ d)
    (hc : ContinuousOn Y (Icc 0 1)) (hstart : Y 0 = 1) (hs : Speed Y G c P Q d)
    {h : ℝ} (hh : 0 < h) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hy : Y v = 1-n*h) (ht : n*h ≤ c) :
    area P (G*(n*h)-d) + 2*G*Q*(n*h) ≤ 2*G*Q*G*v + n*(G*h)^2 := by
  induction n generalizing v with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,mul_zero,zero_sub,add_zero,area,square]
    rw [max_eq_right (neg_nonpos.mpr hd),
      max_eq_right (show -d-P ≤ 0 by linarith only [hd,hP]),sub_self]
    positivity
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hy ht ⊢
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hh.le
    have hsub : ContinuousOn Y (Icc 0 v) :=
      hc.mono (Icc_subset_Icc le_rfl hv')
    obtain ⟨u,⟨hu,huv⟩,hu'⟩ := intermediate_value_Icc' hv hsub
      (show 1-(n:ℝ)*h ∈ Icc (Y v) (Y 0) from
        ⟨by linarith only [hy,hh], by linarith only [hstart,hn]⟩)
    have hprev := ih hu (huv.trans hv') hu' (by linarith only [ht,hh])
    obtain ⟨z,hz,hz'⟩ := hs _ _ _ _ hn hh ht hu huv hv' hu' hy
    have hi := step hG hP hQ hh.le (sub_nonneg.mpr huv) hz hz'
    linarith only [hprev,hi]

/-- The area estimate follows with no analyticity assumptions on
the envelopes. On equal steps of size h the error is G² c h. -/
theorem area_bound (hG : 0 < G) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hd : 0 ≤ d)
    (hc : ContinuousOn Y (Icc 0 1)) (hstart : Y 0 = 1)
    (hs : ∀ x h u v : ℝ, 0 ≤ x → 0 < h → x+h ≤ c →
      0 ≤ u → u ≤ v → v ≤ 1 → Y u = 1-x → Y v = 1-(x+h) →
      ∃ z : ℝ, h ≤ (v-u)*(G-z) ∧ min P (max (G*x-d) 0) * (G-z) ≤ Q*z)
    {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (hy : Y v = 1-c) (ht : 0 < c) :
    max (G*c-d) 0 ^ 2 - max (G*c-d-P) 0 ^ 2 ≤ 2*G*Q*(G*v-c) := by
  change area P (G*c-d) ≤ _
  by_contra! hbad
  let e := area P (G*c-d) - 2*G*Q*(G*v-c)
  have he : 0 < e := sub_pos.mpr hbad
  obtain ⟨n,hn⟩ := exists_nat_gt ((G*c)^2/e)
  have hn' : 0 < (n:ℝ) := (div_nonneg (sq_nonneg _) he.le).trans_lt hn
  let h := c/(n:ℝ)
  have hm : (n:ℝ)*h = c := mul_div_cancel₀ _ hn'.ne'
  have hu := mesh_sum hG.le hP hQ hd hc hstart hs (div_pos ht hn') n hv hv'
    (by change Y v = 1-n*h; rw [hm,hy]) hm.le
  change area P (G*(n*h)-d) + 2*G*Q*(n*h) ≤ 2*G*Q*G*v + n*(G*h)^2 at hu
  rw [hm] at hu
  have hsmall : (n:ℝ)*(G*h)^2 < e := by
    apply lt_of_mul_lt_mul_left _ hn'.le
    rw [← mul_assoc,show (n:ℝ)*n*(G*h)^2 = (G*(n*h))^2 by ring,hm]
    exact (div_lt_iff₀ he).mp hn
  unfold e at hsmall
  linarith only [hu,hsmall]

end WTAP.BinaryEnvelope.Quarter
end
