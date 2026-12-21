module

public import Sharp.Rows
public import Uniform.Frontier.BinarySliceBound

@[expose] public section


/-! Interpolate first in the activation parameter, then in the target.
When both ends belong to one cell, use the actual source as the left
endpoint. This avoids ever querying a target behind the source. -/
namespace WTAP.BinaryEnvelope.Sharp
open BinarySuffix Grid
noncomputable section

variable {d : Data} {b i j L H U : ℕ} {s : Bool} {x r q : ℝ}

private theorem from_rows (hd : d.header = true) (hμ : 0 < d.μ) (hb : b < d.B)
    (hij : i < j) (hj : j ≤ d.N) (hx : 0 ≤ x) (hx' : x ≤ 1) (he : r*d.N = i+x)
    (hl : (L:ℝ)/d.M ≤ q) (hu : q ≤ (H:ℝ)/d.M) (hr : q ≤ r) (hr' : r ≤ 1)
    (h : row d (prepare d.y) b s L H i = true) : bound d b s j r q := by
  obtain ⟨hn,hw,hm,hc,_,_,_,_,_,_,_,_,_,hmono,_⟩ := of_decide_eq_true hd
  have ha : 0 ≤ (L:ℝ)/d.M := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hy : interpolate d.N d.C d.y r ≤ 1 := by
    have H' := interp_anti (n := d.N) (C := d.C) (v := d.y) hn
      (fun i hi => scale_le d.C (hmono ⟨i,hi⟩))
    have hr0 := ha.trans (hl.trans hr)
    have ht := H' ⟨le_rfl,zero_le_one⟩ ⟨hr0,hr'⟩ hr0
    unfold interpolate at ht
    rw [interpolant_zero hn] at ht
    exact ht.trans (d.upper hd 0 (Nat.zero_le _))
  have hk (m : ℕ) (h' : (m:ℝ)/d.M ≤ 1) :
      TestKnot d.M d.W (interpolate d.N d.C d.y r) ((d.μ:ℝ)/d.C) r ((m:ℝ)/d.M) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hm),one_mul] at h'
    exact .inr (.inr (.inl ⟨m,Nat.cast_le.mp h',rfl⟩))
  refine of_knots_between hm hw (div_pos (Int.cast_pos.mpr hμ) (Nat.cast_pos.mpr hc))
    hy hr' (interp_affine hm d.C (d.pay b s)) (interp_affine hw d.C (d.env b s))
    ha (min_le_right ((H:ℝ)/d.M) r) (hk L (hl.trans (hr.trans hr'))) ?_ ?_ hl (le_min hu hr)
  · rcases min_choice ((H:ℝ)/d.M) r with hh|hh
    · have h' := (min_le_right ((H:ℝ)/d.M) r).trans hr'
      rw [hh] at h' ⊢
      exact hk H h'
    · exact .inr (.inl hh)
  · intro z hz hzh hk'
    exact row_sound hd hμ hb hij hj hx hx' he hz (le_min_iff.mp hzh).1
      (le_min_iff.mp hzh).2 hr' hk' h

/-- A lower bound for the real envelope throughout one box, obtained by
evaluating it once at the smallest possible argument and rounding down. -/
private theorem box_envelope (hd : d.header = true) (hb : b < d.B)
    (hi : i < d.N) (hu : q ≤ (H:ℝ)/d.M) (hq : 0 ≤ q) (hr : r ≤ 1) (hqr : q ≤ r)
    (he : r*d.N = i+x) (hx : x ≤ 1) :
    (((d.slope b s i H d.M / ((d.M:ℤ)*d.C) : ℤ) : ℝ) / d.C) ≤
    interpolate d.W d.C (d.env b s) (max (interpolate d.N d.C d.y r - (d.μ:ℝ)/d.C*q) 0) := by
  obtain ⟨hn,hw,hm,hc,_,_,_,_,_,_,_,_,_,hmono,_,hbs⟩ := of_decide_eq_true hd
  have hm' : (0:ℝ) < d.M := Nat.cast_pos.mpr hm
  have hc' : (0:ℝ) < d.C := Nat.cast_pos.mpr hc
  have hn' : (0:ℝ) < d.N := Nat.cast_pos.mpr hn
  let D : ℤ := (d.M:ℤ)*d.C
  have hd' : 0 < D := mul_pos (Int.natCast_pos.mpr hm) (Int.natCast_pos.mpr hc)
  let a := d.arg i H d.M
  let z := max (interpolate d.N d.C d.y r - (d.μ:ℝ)/d.C*q) 0
  have eq : (a:ℝ)/D = max (entry d.C d.y (i+1) - (d.μ:ℝ)/d.C*((H:ℝ)/d.M)) 0 := by
    simp only [a,D,Data.arg, entry, Int.cast_max, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast, Int.cast_zero]
    rw [div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr (mul_pos hm' hc').le),
      zero_mul, ← div_eq_mul_inv]
    congr 1
    field_simp
  have ha := interp_anti (n := d.N) (C := d.C) (v := d.y) hn
    (fun i hi => scale_le d.C (hmono ⟨i,hi⟩))
  have hr0 := hq.trans hqr
  have hy : z ≤ 1 := by
    have hg := ha ⟨le_rfl,zero_le_one⟩ ⟨hr0,hr⟩ hr0
    unfold interpolate at hg
    rw [Grid.interpolant_zero hn] at hg
    exact max_le ((sub_le_self _ (mul_nonneg (d.lower hd) hq)).trans
      (hg.trans (d.upper hd 0 (Nat.zero_le _)))) zero_le_one
  have hle : (a:ℝ)/D ≤ z := by
    rw [eq]
    have hri : r ≤ (↑(i+1 : ℕ):ℝ)/d.N := by
      rw [le_div_iff₀ hn',he,Nat.cast_succ]
      exact add_le_add le_rfl hx
    have hil : (↑(i+1 : ℕ):ℝ)/d.N ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hi)
    have hri' := ha ⟨hr0,hr⟩ ⟨hr0.trans hri,hil⟩ hri
    rw [interp_grid hn _ _ hi] at hri'
    exact max_le_max (sub_le_sub hri' (mul_le_mul_of_nonneg_left hu (d.lower hd))) le_rfl
  have haz : 0 ≤ a := le_max_right _ _
  have had : a ≤ D := by
    have hh := (div_le_one (Int.cast_pos.mpr hd' : (0:ℝ) < D)).mp (hle.trans hy)
    exact_mod_cast hh
  obtain ⟨side,hsd⟩ := d.envelope hw ((hbs ⟨b,hb⟩).1 s)
  have heval := evalNum_div (d.env b s) hw hc hd' haz had
  rw [← hsd] at heval ⊢
  refine le_trans ?_ (side.mono ⟨div_nonneg (by exact_mod_cast haz)
    (by exact_mod_cast hd'.le),hle.trans hy⟩ ⟨le_max_right _ _,hy⟩ hle)
  rw [← heval,div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (Int.cast_pos.mpr hd')).mpr
    (by exact_mod_cast Int.ediv_mul_le (d.slope b s i H d.M) hd'.ne')) hc'.le

/-- Sufficient test for all real activations in an interval and all later
target knots. The resulting lines are constant over the entire strip. -/
private theorem box_sound (hd : d.header = true) (hb : b < d.B)
    (hij : i < j) (hj : j ≤ d.N) (hx : 0 ≤ x) (hx' : x ≤ 1) (he : r*d.N = i+x)
    (hl : (L:ℝ)/d.M ≤ q) (hu : q ≤ (H:ℝ)/d.M) (hcq : q ≤ (d.cap b s : ℝ)/d.M)
    (hr : q ≤ r) (hr' : r ≤ 1)
    (h : box d (prepare d.y) b s L H i = true) : bound d b s j r q := by
  obtain ⟨hn,_,hm,hc,_,_,_,_,_,_,hsize,_,_,_,_,hbs⟩ := of_decide_eq_true hd
  have hm' : (0:ℝ) < d.M := Nat.cast_pos.mpr hm
  have hn' : (0:ℝ) < d.N := Nat.cast_pos.mpr hn
  have hc' : (0:ℝ) < d.C := Nat.cast_pos.mpr hc
  have hj' : j < d.y.size := hsize.symm ▸ Nat.lt_succ_iff.mpr hj
  have hi := hij.trans_le hj
  have hy := source_val d hn hc hi hx hx' he
  let v := d.slope b s i H d.M / ((d.M:ℤ)*d.C)
  let p := raw (d.pay b s) L
  have h₀ : (0:ℝ) ≤ (L:ℝ)/d.M := div_nonneg (Nat.cast_nonneg _) hm'.le
  have h1 := test_values (P' := (p:ℝ)/d.C) (V' := (v:ℝ)/d.C) 1 ⟨p,0⟩ ⟨v,0⟩
    (by decide) hn hc hij hj' (holds_unit hx hx') he hy
    (by simp [Line.val]; field_simp) (by simp [Line.val]; field_simp) h
  have hp := (d.payment hm ((hbs ⟨b,hb⟩).1 s)).mono h₀ hl hcq
  have hL : L ≤ d.M := Nat.cast_le.mp ((div_le_one hm').mp (hl.trans (hr.trans hr')))
  rw [interp_grid hm _ _ hL] at hp
  have hv := box_envelope (s := s) hd hb hi hu (h₀.trans hl) hr' hr he hx'
  have ht : r ≤ (j:ℝ)/d.N := by
    rw [le_div_iff₀ hn',he]
    exact (add_le_add le_rfl hx').trans (by exact_mod_cast hij)
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ht))
    (min_le_min le_rfl hp))

private theorem visit_sound (hd : d.header = true) (hμ : 0 < d.μ) (hb : b < d.B)
    (hij : i < j) (hj : j ≤ d.N) (hx : 0 ≤ x) (hx' : x ≤ 1) (he : r*d.N = i+x)
    (hl : (L:ℝ)/d.M ≤ q) (hu : q ≤ (H:ℝ)/d.M) (hcq : q ≤ (d.cap b s : ℝ)/d.M)
    (hr : q ≤ r) (hr' : r ≤ 1) {z : ℕ}
    (h : visit d (prepare d.y) b s i z L H = true) : bound d b s j r q := by
  induction z generalizing L H with
  | zero => exact from_rows hd hμ hb hij hj hx hx' he hl hu hr hr' h
  | succ z ih =>
    obtain ⟨hn,_,hm,_⟩ := of_decide_eq_true hd
    have hri : r ≤ (↑(i+1 : ℕ):ℝ)/d.N := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hn),he,Nat.cast_succ]
      exact add_le_add le_rfl hx'
    have hle : L*d.N ≤ (i+1)*d.M := by
      exact_mod_cast (div_le_div_iff₀ (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)).mp
        (hl.trans (hr.trans hri))
    rw [visit,ite_eq_right (not_lt.mpr hle)] at h
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact box_sound hd hb hij hj hx hx' he hl hu hcq hr hr' h
    split at h
    · exact from_rows hd hμ hb hij hj hx hx' he hl hu hr hr' h
    · obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp h
      rcases le_total q (↑((L+H)/2:ℕ)/d.M:ℝ) with hq|hq
      · exact ih hl hq a
      · exact ih hq hu c

private theorem target {n C : ℕ} {v : Array ℤ} {u V P : ℝ}
    (hn : 0 < n) (hr : 0 ≤ r) (hu : r ≤ u) (hu' : u ≤ 1) (hp : 0 ≤ P)
    (h : ∀ j : ℕ, cell n r < j → j ≤ n →
      interpolate n C v r - entry C v j ≤ ((j:ℝ)/n-r)*V + P) :
    interpolate n C v r - interpolate n C v u ≤ (u-r)*V + P := by
  let k := cell n u
  have hk : k < n := cell_lt hn u
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨a,c,hf⟩ := interp_affine hn C v k hk
  let R := (↑(k+1:ℕ):ℝ)/n
  have hR : R*n = (k:ℝ)+1 := by rw [show R = _ from rfl,div_mul_cancel₀ _ hn'.ne',Nat.cast_succ]
  have hkl : (k:ℝ) ≤ u*n := sub_nonneg.mp (weight_nonneg n (hr.trans hu))
  have hku : u*n ≤ (k:ℝ)+1 := by
    have he : u*n-(k:ℝ) ≤ 1 := weight_le_one hn hu'
    linarith
  have hc : cell n r ≤ k := cell_mono n hu
  rw [hf u hkl hku]
  rcases le_total (a+V) 0 with hz|hz
  · have hh := h (k+1) (Nat.lt_succ_of_le hc) hk
    rw [← interp_grid hn C v hk] at hh
    rw [hf R (by rw [hR]; linarith) hR.le] at hh
    have huR : u ≤ R := (le_div_iff₀ hn').mpr (by simpa using hku)
    unfold R at *
    linarith only [hh,mul_le_mul_of_nonpos_right huR hz]
  · rcases hc.eq_or_lt with he|hlt
    · have hrk : (k:ℝ) ≤ r*n := by rw [← he]; exact sub_nonneg.mp (weight_nonneg n hr)
      rw [hf r hrk ((mul_le_mul_of_nonneg_right hu hn'.le).trans hku)]
      linarith only [hp,mul_le_mul_of_nonneg_right hu hz]
    · have hh := h k hlt hk.le
      rw [← interp_grid hn C v hk.le,hf ((k:ℝ)/n) (by rw [div_mul_cancel₀ _ hn'.ne'])
        (by rw [div_mul_cancel₀ _ hn'.ne']; linarith)] at hh
      linarith only [hh,mul_le_mul_of_nonneg_right ((div_le_iff₀ hn').mpr hkl) hz]

def exactGrid (d : Data) (L U b : ℕ) (s : Bool) : Prop :=
  ∀ q r a : ℝ, (L:ℝ)/d.M ≤ q → q ≤ (U:ℝ)/d.M → q ≤ (d.cap b s : ℝ)/d.M →
    q ≤ r → 0 < a → r+a ≤ 1 →
    drop (interpolate d.N d.C d.y) ((d.μ:ℝ)/d.C) (interpolate d.M d.C (d.pay b s) q) r a ≤
      a * interpolate d.W d.C (d.env b s) (max (interpolate d.N d.C d.y r - (d.μ:ℝ)/d.C*q) 0)

theorem branch_sound (hd : d.header = true) (hμ : 0 < d.μ) (hb : b < d.B)
    (h : branch d (prepare d.y) b s L U = true) : exactGrid d L U b s := by
  obtain ⟨hn,_,hm,_,_,_,_,_,_,_,_,_,_,_,_,hbs⟩ := of_decide_eq_true hd
  intro q r a hl hu hc hr ha he
  have hm' : (0:ℝ) < d.M := Nat.cast_pos.mpr hm
  let H := min U (d.cap b s)
  have hh : q ≤ (H:ℝ)/d.M := by
    rw [le_div_iff₀ hm',show (H:ℝ) = _ from Nat.cast_min _ _]
    exact le_min ((le_div_iff₀ hm').mp hu) ((le_div_iff₀ hm').mp hc)
  have hle : L ≤ H := Nat.cast_le.mp ((div_le_div_iff_of_pos_right hm').mp (hl.trans hh))
  simp only [branch,show L ≤ min U (d.cap b s) from hle,ite_true] at h
  have hq0 := (div_nonneg (Nat.cast_nonneg _) hm'.le).trans hl
  have hr0 := hq0.trans hr
  have hu' := le_add_of_nonneg_right ha.le (a := r)
  have hr' := hu'.trans he
  let i := cell d.N r
  have hg (j : ℕ) (hij : i < j) (hj : j ≤ d.N) : bound d b s j r q :=
    visit_sound hd hμ hb hij hj (weight_nonneg d.N hr0) (weight_le_one hn hr')
      (by simp [weight,i]) hl hh hc hr hr' (List.all_eq_true.mp h i (List.mem_range.mpr (cell_lt hn r)))
  let V := interpolate d.W d.C (d.env b s) (max (interpolate d.N d.C d.y r - (d.μ:ℝ)/d.C*q) 0)
  let P := interpolate d.M d.C (d.pay b s) q
  have hp := (d.payment hm ((hbs ⟨b,hb⟩).1 s)).nonneg q hq0 hc
  have h₁ := target (C := d.C) (v := d.y) (V := V) hn hr0 hu' he hp (by
    intro j hij hj
    exact (hg j hij hj).trans (add_le_add le_rfl (min_le_right _ _)))
  have h₂ := target (C := d.C) (v := d.y) (V := V + (d.μ:ℝ)/d.C) hn hr0 hu' he
    (le_refl 0) (by
      intro j hij hj
      rw [add_zero,mul_add,mul_comm _ ((d.μ:ℝ)/d.C)]
      exact (hg j hij hj).trans (add_le_add le_rfl (min_le_left _ _)))
  change _ - min _ P ≤ a*V
  rw [sub_le_iff_le_add, ← min_add_add_left, le_min_iff]
  exact ⟨by linarith only [h₂],by linarith only [h₁]⟩

end
end WTAP.BinaryEnvelope.Sharp
