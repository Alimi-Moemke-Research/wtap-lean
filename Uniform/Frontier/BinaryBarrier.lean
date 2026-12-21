module

public import Uniform.Frontier.BinaryObstruction

@[expose] public section


/-! # Universal lower bound on the scalar binary test

Use the row at activation mass zero twice. A descent of height h on
one copy and another descent of the same height on the other copy
need total length at least 4h/g if their initial levels sum to one.
The induction pairs the top step of the first copy with the bottom
step of the second. It needs no monotonicity of the row.
-/
noncomputable section
namespace WTAP.BinaryEnvelope
open Set

variable {g μ k : ℝ} {Y : ℝ → ℝ} {s t : Side g}

def Descent (s : Side g) (Y : ℝ → ℝ) : Prop :=
  ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → 0 ≤ Y x →
    Y x - Y y ≤ (y-x)*s.W (Y x)

/-- A form of the arithmetic-harmonic mean inequality without division. -/
private theorem two_drops {a b h x y : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hh : 0 < h) (hx : h ≤ a*x) (hy : h ≤ b*y) (hc : x+y ≤ g) :
    4*h ≤ (a+b)*g := by
  have hp : 0 < a := ha.lt_of_ne (by rintro rfl; simp at hx; exact hh.not_ge hx)
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg hp hb)
  linarith only [mul_le_mul_of_nonneg_right hx hb, mul_le_mul_of_nonneg_right hy ha,
    mul_le_mul_of_nonneg_left hc (mul_nonneg ha hb),mul_nonneg (sq_nonneg (a-b)) hg]

theorem descent_level {l r b : ℝ} (hc : ContinuousOn Y (Icc 0 1))
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) (h : Y r ≤ b) (h' : b ≤ Y l) :
    ∃ x ∈ Icc l r, Y x = b :=
  intermediate_value_Icc' hlr (hc.mono (Icc_subset_Icc hl hr)) ⟨h,h'⟩

theorem paired_spans (hg : 0 ≤ g) (hs : Descent s Y) (ht : Descent t Y)
    (hcomp : Compatible s t) (hc : ContinuousOn Y (Icc 0 1))
    {h : ℝ} (hh : 0 < h) (n : ℕ) {l r u v : ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hleft : 0 ≤ Y r) (hright : 0 ≤ Y v)
    (hpair : Y l + Y v + h = 1)
    (h₁ : Y l - Y r = n*h) (h₂ : Y u - Y v = n*h) :
    4*(n:ℝ)*h ≤ (r-l+(v-u))*g := by
  induction n generalizing l r u v with
  | zero =>
    rw [Nat.cast_zero,mul_zero,zero_mul]
    exact mul_nonneg (add_nonneg (sub_nonneg.mpr hlr) (sub_nonneg.mpr huv)) hg
  | succ n ih =>
    rw [Nat.cast_succ] at h₁ h₂ ⊢
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hh.le
    obtain ⟨x,⟨hlx,hxr⟩,hx⟩ := descent_level (b := Y l-h) hc hl hlr hr
      (by linarith only [hn,h₁]) (sub_le_self _ hh.le)
    obtain ⟨y,⟨huy,hyv⟩,hy⟩ := descent_level (b := Y v+h) hc hu huv hv
      (le_add_of_nonneg_right hh.le) (by linarith only [hn,h₂])
    have hl' : 0 ≤ Y l := by linarith only [hleft,h₁,hn,hh]
    have hy' : 0 ≤ Y y := by linarith only [hright,hy,hh]
    have hs' := hs l x hl hlx (hxr.trans hr) hl'
    have ht' := ht y v (hu.trans huy) hyv hv hy'
    have ht₀ := hcomp (Y l) ⟨hl',by linarith only [hpair,hright,hh]⟩
    rw [show 1-Y l = Y y by linarith only [hy,hpair]] at ht₀
    have hstep := two_drops hg (sub_nonneg.mpr hlx) (sub_nonneg.mpr hyv) hh
      (by linarith only [hs',hx] : h ≤ (x-l)*s.W (Y l))
      (by linarith only [ht',hy] : h ≤ (v-y)*t.W (Y y)) ht₀
    have hprev := ih (hl.trans hlx) hxr hr hu huy (hyv.trans hv) hleft hy'
      (by linarith only [hx,hy,hpair]) (by linarith only [h₁,hx]) (by linarith only [h₂,hy])
    linarith only [hstep,hprev]

/-- Divide the middle band into steps of height h. The initial drop
from 1 to 1-c-h is bounded using just one envelope. -/
private theorem band (hg : 0 ≤ g) (hs : Descent s Y) (ht : Descent t Y)
    (hcomp : Compatible s t) (hc : ContinuousOn Y (Icc 0 1))
    (hstart : Y 0 = 1) {c : ℝ} (hfinish : Y 1 ≤ c) (hc₀ : 0 ≤ c)
    {h : ℝ} (hh : 0 < h) (n : ℕ) (he : ((n:ℝ)+1)*h = 1-2*c) :
    2 - 3*c - h ≤ g := by
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hh.le
  obtain ⟨v,⟨hv,hv'⟩,hy⟩ := descent_level hc le_rfl zero_le_one le_rfl hfinish
    (by linarith only [he,hn,hh,hstart])
  obtain ⟨u,⟨hu,huv⟩,hz⟩ := descent_level (b := 1-c-h) hc le_rfl hv hv'
    (by linarith only [hy,hn,he]) (by linarith only [hh,hc₀,hstart])
  have hy' : 0 ≤ Y v := hc₀.trans hy.ge
  have hp := paired_spans hg hs ht hcomp hc hh n hu huv hv' hu huv hv' hy' hy'
    (by linarith only [hz,hy]) (by linarith only [he,hz,hy]) (by linarith only [he,hz,hy])
  have hi := hs 0 u le_rfl hu (huv.trans hv') (by rw [hstart]; exact zero_le_one)
  rw [hstart,hz,sub_zero] at hi
  linarith only [he,hp,hi,mul_le_mul_of_nonneg_left s.cap hu,
    mul_le_mul_of_nonneg_right hv' hg]

/-- The activation-zero row alone forces this tradeoff. -/
private theorem band_limit (hg : 0 ≤ g) (hs : Descent s Y) (ht : Descent t Y)
    (hcomp : Compatible s t) (hc : ContinuousOn Y (Icc 0 1))
    (hstart : Y 0 = 1) {c : ℝ} (hfinish : Y 1 ≤ c) (hc₀ : 0 ≤ c) :
    2 ≤ g + 3*c := by
  have hi := hs 0 1 le_rfl zero_le_one le_rfl (by rw [hstart]; exact zero_le_one)
  rw [hstart,sub_zero,one_mul] at hi
  by_contra! hbad
  have hpos : 0 < 2-(g+3*c) := sub_pos.mpr hbad
  have hw : 0 < 1-2*c := by linarith only [hi,hfinish,s.cap,hbad]
  obtain ⟨n,hn⟩ := exists_nat_gt ((1-2*c) / (2-(g+3*c)))
  have hn' : 0 < (n:ℝ)+1 := by positivity
  let h := (1-2*c) / ((n:ℝ)+1)
  have he : ((n:ℝ)+1)*h = 1-2*c := mul_div_cancel₀ _ hn'.ne'
  have hu : h < 2-(g+3*c) := by
    apply (div_lt_iff₀ hn').mpr
    linarith only [(div_lt_iff₀ hpos).mp hn,hpos]
  have hb := band hg hs ht hcomp hc hstart hfinish hc₀ (div_pos hw hn') n he
  linarith only [hb,hu]

namespace Sliced
open WTAP.Price (Bonus)
variable {Z : ℝ → ℝ → ℝ}

private theorem from_zero {P : ℝ → ℝ} (hp : Bonus P 0) (hd : Diagonal s P Z μ 0)
    (hm : 0 ≤ μ) : Descent s (fun r => Z r 0) := by
  intro x y hx hxy hy hz
  rcases hxy.eq_or_lt with rfl|hlt
  · simp
  have ha := sub_pos.mpr hlt
  have hh := hd 0 x (y-x) le_rfl le_rfl hx ha (by linarith)
  unfold drop at hh
  rwa [add_sub_cancel, hp.zero,min_eq_right (mul_nonneg hm ha.le),
    sub_zero,mul_zero,sub_zero,max_eq_left hz] at hh

theorem Certificate.zero_row (H : Certificate g μ k Z) : 2 ≤ g + 3*(μ-k) := by
  obtain ⟨s,t,P,Q,hP,hQ,_,hcomp,hd,hf⟩ := H.fork 0 0 le_rfl le_rfl (by norm_num)
  have hum : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hc := H.cont 0 hum
  have he : Z 1 0 ≤ μ-k :=
    (H.mono 1 ⟨zero_le_one,le_rfl⟩ hum ⟨zero_le_one,le_rfl⟩ zero_le_one).trans H.finish
  have h := diagonal s (fun r => Z r 0) H.hμ (hP.nonneg _ le_rfl le_rfl)
    le_rfl hc (H.upper _ hum) (fun u b => hd 0 u b le_rfl le_rfl)
    le_rfl zero_lt_one (by norm_num) 0 hum
  simp only [drop,H.start,hP.zero,zero_add,mul_zero,mul_one,sub_zero,
    min_eq_right H.hμ,s.zero,max_eq_left zero_le_one] at h
  have hp : 0 ≤ μ-k := by linarith only [h,he]
  exact band_limit H.hg (from_zero hP hd H.hμ) (from_zero hQ hf H.hμ) hcomp hc H.start he hp

/-- Lower bound on the scalar certificate. -/
theorem Certificate.barrier (H : Certificate g μ k Z) : 19/11 ≤ g + 2*μ := by
  have h₄ := H.bonus_bound 4 (by norm_num)
  have h₅ := H.bonus_bound 5 (by norm_num)
  norm_num at h₄ h₅
  linarith only [h₄,h₅,H.zero_row]

end Sliced

theorem Certificate.zero_row (H : Certificate g μ k Y) : 2 ≤ g + 3*(μ-k) :=
  H.sliced.zero_row

theorem Certificate.barrier (H : Certificate g μ k Y) : 19/11 ≤ g + 2*μ :=
  H.sliced.barrier

#print axioms Sliced.Certificate.zero_row
#print axioms Sliced.Certificate.barrier
#print axioms Certificate.barrier
end WTAP.BinaryEnvelope
end
