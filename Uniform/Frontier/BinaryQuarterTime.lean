module

public import Uniform.Frontier.BinaryBarrier

@[expose] public section


/-! The first crossing of a sloped line. This selects an auxiliary
level c with both the required time and the required lower bound on
the entire row, without assuming the row is nonincreasing. -/
noncomputable section
namespace WTAP.BinaryEnvelope.Quarter
open Set

variable {g μ k : ℝ} {Y : ℝ → ℝ} {s t : Side g}

private theorem tail (hg : 0 ≤ g) (hs : Descent s Y) (ht : Descent t Y)
    (hcomp : Compatible s t) (hc : ContinuousOn Y (Icc 0 1))
    {c v : ℝ} (h0 : 0 ≤ c) (h1 : c < 1/2) (hy : Y 1 ≤ c)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hz : Y v = 1-c) :
    2*(1-2*c) ≤ (1-v)*g := by
  by_contra! hbad
  let e := 2*(1-2*c)-(1-v)*g
  have he : 0 < e := sub_pos.mpr hbad
  have hw : 0 < 1-2*c := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(1-2*c)/e)
  have hn' : 0 < (n:ℝ)+1 := by positivity
  let h := (1-2*c) / ((n:ℝ)+1)
  have hh : 0 < h := div_pos hw hn'
  have ha : ((n:ℝ)+1)*h = 1-2*c := mul_div_cancel₀ _ hn'.ne'
  have hu : 2*h < e := by
    unfold h
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hn').mpr
    linarith only [(div_lt_iff₀ he).mp hn,he]
  obtain ⟨z,⟨hvz,hz'⟩,hz₁⟩ := descent_level hc hv hv' le_rfl hy (by linarith only [hz,hw])
  obtain ⟨x,⟨hvx,hxz⟩,hx⟩ := descent_level (b := 1-c-h) hc hv hvz hz'
    (by linarith only [hz₁,ha,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hh.le])
    (by linarith only [hz,hh])
  have hy' := h0.trans hz₁.ge
  have hp := paired_spans hg hs ht hcomp hc hh n
    (hv.trans hvx) hxz hz' (hv.trans hvx) hxz hz' hy' hy'
    (by linarith only [hx,hz₁]) (by linarith only [ha,hx,hz₁]) (by linarith only [ha,hx,hz₁])
  unfold e at hu
  linarith only [hu,ha,hp,mul_le_mul_of_nonneg_right hz' hg,mul_le_mul_of_nonneg_right hvx hg]

private theorem first {f : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hf : ContinuousOn f (Icc 0 a)) (h0 : b < f 0) (h1 : f a ≤ b) :
    ∃ x ∈ Icc 0 a, f x = b ∧ ∀ u ∈ Icc 0 x, b ≤ f u := by
  let K := Icc 0 a ∩ f ⁻¹' ({b} : Set ℝ)
  have hc : IsClosed K := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset hc inter_subset_left
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' ha hf (show b ∈ Icc (f a) (f 0) from ⟨h1,h0.le⟩)
  obtain ⟨x,⟨hx,hxe⟩,hmin⟩ := hK.exists_isLeast ⟨z,hz,he⟩
  refine ⟨x,hx,hxe,?_⟩
  intro u hu
  by_contra! hbad
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc' hu.1
    (hf.mono (Icc_subset_Icc le_rfl (hu.2.trans hx.2)))
    (show b ∈ Icc (f u) (f 0) from ⟨hbad.le,h0.le⟩)
  have hxy := hmin (show y ∈ K from ⟨⟨hy.1,hy.2.trans (hu.2.trans hx.2)⟩,hy'⟩)
  have heq : y = u := hy.2.antisymm (hu.2.trans hxy)
  exact hbad.ne (heq ▸ hy')

theorem crossing {G c₀ : ℝ} (hg : 0 ≤ g) (hG : g ≤ G) (hG' : G < 2)
    (hs : Descent s Y) (ht : Descent t Y) (hcomp : Compatible s t)
    (hc : ContinuousOn Y (Icc 0 1)) (hstart : Y 0 = 1)
    (h0 : 0 ≤ c₀) (h1 : c₀ < 1/2) (hend : Y 1 ≤ c₀) :
    ∃ c v : ℝ, 0 < c ∧ c ≤ c₀ ∧ 0 ≤ v ∧ v ≤ 1 ∧ Y v = 1-c ∧
      0 ≤ G+3*c-2 ∧ G*v-c = G+3*c-2 ∧
      ∀ r ∈ Icc (0:ℝ) 1, min (1-c) (1-G*r+(G+3*c-2)) ≤ Y r := by
  have hgp := hg.trans hG
  obtain ⟨a,⟨ha,ha'⟩,hya⟩ := descent_level (b := 1-c₀) hc le_rfl zero_le_one le_rfl
    (by linarith only [hend,h1]) (by linarith only [h0,hstart])
  have hspan := tail hg hs ht hcomp hc h0 h1 hend ha ha' hya
  have hlast : G*a ≤ G+4*c₀-2 := by
    linarith only [hspan,mul_le_mul_of_nonneg_left hG (sub_nonneg.mpr ha')]
  let f (z : ℝ) := G*z + 4*Y z
  have hf : ContinuousOn f (Icc 0 a) :=
    (continuousOn_const.mul continuousOn_id).add
      (continuousOn_const.mul (hc.mono (Icc_subset_Icc le_rfl ha')))
  obtain ⟨v,⟨hv,hva⟩,hyv,hmin⟩ := first (b := G+2) ha hf
    (by unfold f; linarith only [hstart,hG']) (by unfold f; linarith only [hlast,hya])
  let c := 1-Y v
  have hv' := hva.trans ha'
  have he : G*v-c = G+3*c-2 := by unfold c; unfold f at hyv; linarith only [hyv]
  have hle : c ≤ c₀ := by linarith only [he,hlast,mul_le_mul_of_nonneg_left hva hgp]
  have hp : Y v = 1-c := by unfold c; ring
  have hy := hs 0 v le_rfl hv hv' (by linarith only [hstart])
  rw [hstart,hp,sub_zero] at hy
  have hD : 0 ≤ G+3*c-2 := by
    linarith only [hy,he,mul_le_mul_of_nonneg_left (s.cap.trans hG) hv]
  refine ⟨c,v,by linarith only [hD,hG'],hle,hv,hv',hp,hD,he,?_⟩
  intro r hr
  rcases le_total r v with h|h
  · apply min_le_of_left_le
    have hu := hmin r ⟨hr.1,h⟩
    unfold f at hu
    linarith only [hu,he,mul_le_mul_of_nonneg_left h hgp]
  · apply min_le_of_right_le
    have hy' : 0 ≤ Y v := by linarith only [hp,hle,h1]
    have hz := hs v r hv h hr.2 hy'
    have hc' : s.W (Y v) ≤ G :=
      (s.mono ⟨hy',by linarith only [hp,hD,hG']⟩ ⟨zero_le_one,le_rfl⟩
        (by linarith only [hp,hD,hG'])).trans (s.cap.trans hG)
    linarith only [hz,hp,he,mul_le_mul_of_nonneg_left hc' (sub_nonneg.mpr h)]

end WTAP.BinaryEnvelope.Quarter
end
