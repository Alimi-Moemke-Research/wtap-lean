module

public import Uniform.Frontier.BinaryQuarterAlgebra
public import Uniform.Frontier.BinaryQuarterSum
public import Uniform.Frontier.BinaryQuarterTime

@[expose] public section


/-! # The 7/4 barrier for scalar binary fork certificates

At the fork of capacities one and zero, the terminal test on the
first branch limits how quickly the zero-activation row can descend
on the second. These estimates are independent of any piecewise
linear representation of the envelopes or the potentials.
-/
noncomputable section
namespace WTAP.BinaryEnvelope
open Set
open WTAP.Price (Bonus)

variable {G g μ k c : ℝ} {Y : ℝ → ℝ → ℝ} {s t : Side g}

namespace Quarter

/-- Optimize the two available estimates by the choice of remaining
birth mass w. The conclusion uses only products, including at z = G. -/
private theorem optimize {p B x z : ℝ} (hG : 0 < G) (hm : 0 ≤ μ) (hp : 0 ≤ p)
    (hB : 0 < B) (hcap : p+B ≤ G) (hx : 0 ≤ x) (hz : 0 ≤ z) (hz' : z ≤ G)
    (ht : ∀ w : ℝ, 0 < w → w ≤ 1 → min (min p (G*w-B)) (x-μ*w) ≤ w*z) :
    min ((G+μ)*p) (max (G*x-μ*B) 0) * (G-z) ≤ (G+μ)*B*z := by
  have hS := add_pos_of_pos_of_nonneg hG hm
  let w := min ((p+B)/G) ((x+B)/(G+μ))
  have hw : 0 < w := lt_min (div_pos (by linarith) hG) (div_pos (by linarith) hS)
  have hw₁ : w*G ≤ p+B := (le_div_iff₀ hG).mp (min_le_left _ _)
  have hw₂ : w*(G+μ) ≤ x+B := (le_div_iff₀ hS).mp (min_le_right _ _)
  have hi := ht w hw (by apply le_of_mul_le_mul_right _ hG; linarith only [hw₁,hcap])
  rw [min_eq_right (by linarith only [hw₁] : G*w-B ≤ p),
    min_eq_left (by linarith only [hw₂] : G*w-B ≤ x-μ*w)] at hi
  have hr := sub_nonneg.mpr hz'
  rcases min_choice ((p+B)/G) ((x+B)/(G+μ)) with h|h
  · have he : w*G = p+B := (eq_div_iff hG.ne').mp h
    have hu : p*(G-z) ≤ B*z := by
      linarith only [mul_le_mul_of_nonneg_right hi hG.le,
        congrArg (fun r => r*(G-z)) he]
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr)
    linarith only [mul_le_mul_of_nonneg_left hu hS.le]
  · have he : w*(G+μ) = x+B := (eq_div_iff hS.ne').mp h
    have hu : x*(G-z) ≤ B*(μ+z) := by
      linarith only [mul_le_mul_of_nonneg_right hi hS.le,
        congrArg (fun r => r*(G-z)) he]
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr)
    rcases max_choice (G*x-μ*B) 0 with he|he
    · rw [he]
      linarith only [mul_le_mul_of_nonneg_left hu hG.le]
    · rw [he,zero_mul]
      exact mul_nonneg (mul_nonneg hS.le hB.le) hz

private theorem from_zero {P : ℝ → ℝ} {m : ℝ} (hp : Bonus P m)
    (hd : Sliced.Diagonal s P Y μ m) (hm : 0 ≤ μ) (hm' : 0 ≤ m) :
    Descent s (fun r => Y r 0) := by
  intro x y hx hxy hy hz
  rcases hxy.eq_or_lt with rfl|hlt
  · simp
  have ha := sub_pos.mpr hlt
  have hh := hd 0 x (y-x) le_rfl hm' hx ha (by linarith)
  unfold drop at hh
  rwa [add_sub_cancel, hp.zero,min_eq_right (mul_nonneg hm ha.le),
    sub_zero,mul_zero,sub_zero,max_eq_left hz] at hh

/-- Activate the entire previous mass at r and take the batch to 1.
The actual terminal cap is μ-k, even if the auxiliary c is smaller. -/
private theorem endpoint (H : Sliced.Certificate g μ k Y)
    {P : ℝ → ℝ} (hp : Bonus P 1) (hb : P 1 ≤ k)
    (hd : Sliced.Diagonal s P Y μ 1)
    (hrow : ∀ r ∈ Icc (0:ℝ) 1, min (1-c) (1-G*r+(G+3*c-2)) ≤ Y r 0)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (w : ℝ) (hw : 0 < w) (hw' : w ≤ 1) :
    min (min (1-c-μ) (G*w-(1+μ-3*c))) (x-μ*w) ≤ w*s.W x := by
  let r := 1-w
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hw',sub_le_self _ hw.le⟩
  have he : r+w = 1 := sub_add_cancel _ _
  have ht := diagonal s (fun a => Y a r) H.hμ (hp.nonneg _ hr.1 hr.2) hr.1
    (H.cont _ hr) (H.upper _ hr) (fun u b => hd r u b hr.1 hr.2)
    le_rfl hw he.le x hx
  unfold drop at ht
  rw [he] at ht
  have hu := (min_le_right (μ*w) (P r)).trans ((hp.mono hr.1 hr.2 le_rfl).trans hb)
  have hv : Y 1 r ≤ μ-k :=
    (H.mono 1 ⟨zero_le_one,le_rfl⟩ hr ⟨zero_le_one,le_rfl⟩ hr.2).trans H.finish
  rcases le_total 0 (Y r r-μ*r-x) with h|h
  · rw [max_eq_left h] at ht
    apply min_le_of_right_le
    unfold r at ht hu hv
    linarith only [ht,hu,hv]
  · rw [max_eq_right h] at ht
    apply min_le_of_left_le
    have hy := (hrow r hr).trans
      (H.mono r hr ⟨le_rfl,hr.1⟩ ⟨hr.1,le_rfl⟩ hr.1)
    rw [show G*w-(1+μ-3*c) = 1-G*r+(G+3*c-2)-μ by unfold r; ring,
      min_sub_sub_right]
    linarith only [ht,hu,hv,hy]

set_option maxHeartbeats 600000 in
private theorem clock (H : Sliced.Certificate g μ k Y)
    (hG : 0 < G) (hg : g ≤ G) (hm : μ ≤ 1/2)
    {P : ℝ → ℝ} (hp : Bonus P 1) (hb : P 1 ≤ k)
    (hd : Sliced.Diagonal s P Y μ 1) (hcomp : Compatible s t)
    (hdesc : Descent t (fun r => Y r 0))
    (hc : 0 < c) (hc' : c < 1/2) (hcm : c ≤ μ)
    (hD : 0 ≤ G+3*c-2) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hy : Y v 0 = 1-c) (he : G*v-c = G+3*c-2)
    (hrow : ∀ r ∈ Icc (0:ℝ) 1, min (1-c) (1-G*r+(G+3*c-2)) ≤ Y r 0) :
    let B := 1+μ-3*c
    let u := G*c-μ*B
    max u 0 ^ 2 - max (u-(G+μ)*(1-c-μ)) 0 ^ 2 ≤
      2*G*((G+μ)*B)*(G+3*c-2) := by
  have hB : 0 < 1+μ-3*c := by linarith only [hcm,hc']
  have hS := add_pos_of_pos_of_nonneg hG H.hμ
  have hP : 0 ≤ 1-c-μ := by linarith only [hm,hc']
  dsimp only
  rw [← he]
  refine area_bound hG (mul_nonneg hS.le hP) (mul_nonneg hS.le hB.le) (mul_nonneg H.hμ hB.le)
    (H.cont 0 ⟨le_rfl,zero_le_one⟩) H.start ?_ hv hv' hy hc
  intro x h l u hx hh hxc hl hlu hu hyl hyu
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx,by linarith only [hxc,hc',hh]⟩
  have hz : s.W x ≤ G :=
    (s.mono hx' ⟨zero_le_one,le_rfl⟩ hx'.2).trans (s.cap.trans hg)
  refine ⟨s.W x,?_,optimize hG H.hμ hP hB (by linarith only [hc,hD])
    hx (s.nonneg hx') hz (endpoint H hp hb hd hrow hx')⟩
  have hs := hdesc l u hl hlu hu (show 0 ≤ Y l 0 by rw [hyl]; exact sub_nonneg.mpr hx'.2)
  simp only [hyl,hyu] at hs
  have ht : t.W (1-x) ≤ G-s.W x := by linarith only [hcomp x hx',hg]
  linarith only [hs,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hlu)]

theorem impossible (H : Sliced.Certificate g μ k Y) (hg : g ≤ G)
    (he : G+2*μ = 7/4) : False := by
  have hn (n : ℕ) (hn : 0 < n) :
      2 - (G + 2*μ) ≤ G/n + ((n:ℝ)-3)*k := by
    have hb := H.bonus_bound n hn
    linarith only [hb,hg,div_le_div_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) n)]
  have h₃ := hn 3 (by norm_num)
  have h₄ := hn 4 (by norm_num)
  have h₅ := hn 5 (by norm_num)
  have h₆ := hn 6 (by norm_num)
  norm_num at h₃ h₄ h₅ h₆
  have hG : 0 < G := by linarith only [he,h₃]
  have hm : μ ≤ 1/2 := by linarith only [he,h₃]
  have h0 : 0 ≤ μ-k := by linarith only [he,H.hμ,hg,H.zero_row]
  have h1 : μ-k < 1/2 := by linarith only [he,hm,H.hk,h₄]
  have hend : Y 1 0 ≤ μ-k :=
    (H.mono 1 ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩
      zero_le_one).trans H.finish
  obtain ⟨s,t,P,Q,hP,hQ,hb,hs,hd,hf⟩ := H.fork 1 0 zero_le_one le_rfl (by norm_num)
  rw [hQ.zero,add_zero] at hb
  have ht := from_zero hQ hf H.hμ le_rfl
  obtain ⟨c,v,hc,hc₀,hv,hv',hy,hD,hv₀,hrow⟩ :=
    crossing H.hg hg (by linarith only [he,H.hμ]) (from_zero hP hd H.hμ zero_le_one)
      ht hs (H.cont 0 ⟨le_rfl,zero_le_one⟩) H.start h0 h1 hend
  have hcm : c ≤ μ := hc₀.trans (sub_le_self _ H.hk)
  have hclock := clock H hG hg hm hP hb hd hs ht hc (hc₀.trans_lt h1)
    hcm hD hv hv' hy hv₀ hrow
  exact (incompatible H.hμ hm he hcm hD (by linarith only [h₄,he,hc₀])
    (by linarith only [h₅,he,hc₀]) (by linarith only [h₆,he,hc₀])).not_ge hclock

end Quarter

theorem Sliced.Certificate.quarter (H : Sliced.Certificate g μ k Y) : 7/4 < g + 2*μ := by
  by_contra! h
  exact Quarter.impossible (G := 7/4-2*μ) H (by linarith) (by ring)

theorem Certificate.quarter {Z : ℝ → ℝ} (H : Certificate g μ k Z) : 7/4 < g + 2*μ :=
  H.sliced.quarter

#print axioms Sliced.Certificate.quarter
#print axioms Certificate.quarter
end WTAP.BinaryEnvelope
end
