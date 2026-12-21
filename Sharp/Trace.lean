module

public import Sharp.Cells
public import Uniform.Frontier.BinaryCertificate

@[expose] public section


/-! Each affine trace is checked over its full intersection with the strip.
The extension at negative envelope arguments is handled separately. -/
namespace WTAP.BinaryEnvelope.Sharp
open BinarySuffix
noncomputable section

def bound (d : Data) (b : ℕ) (s : Bool) (j : ℕ) (r q : ℝ) : Prop :=
  let Y := interpolate d.N d.C d.y
  let μ := (d.μ:ℝ)/d.C
  let V := interpolate d.W d.C (d.env b s) (max (Y r - μ*q) 0)
  Y r - entry d.C d.y j ≤ ((j:ℝ)/d.N-r)*V +
    min (μ*((j:ℝ)/d.N-r)) (interpolate d.M d.C (d.pay b s) q)

variable {d : Data} {b i j L H : ℕ} {s : Bool} {x r q : ℝ} {w : Window}

theorem test_values {P' V' : ℝ} (S : ℤ) (P V : Line) (hs : 0 < S)
    (hn : 0 < d.N) (hc : 0 < d.C) (hij : i < j) (hj : j < d.y.size)
    (hw : Holds w x) (he : r*d.N = i+x)
    (hy : (source d i).val x = d.C * interpolate d.N d.C d.y r)
    (hp : P.val x = S*(d.C:ℝ)*P') (hv : V.val x = S*(d.C:ℝ)*V')
    (h : test d (prepare d.y) i S P V w = true) :
    interpolate d.N d.C d.y r - entry d.C d.y j ≤ ((j:ℝ)/d.N-r)*V' +
      min (((d.μ:ℝ)/d.C)*((j:ℝ)/d.N-r)) P' := by
  simp only [test,hw.nonempty,Bool.false_eq_true,ite_false,Bool.and_eq_true] at h
  have hk := mul_pos (Int.natCast_pos.mpr hn) hs
  have a := bern_sound _ _ _ _ _ _ hij hj hk hw h.1
  have c := bern_sound _ _ _ _ _ _ hij hj hk hw h.2
  simp only [sub_val,times_val,add_val,hy,hp,hv,Int.cast_mul,Int.cast_natCast,← he] at a c
  have hn' : (0:ℝ) < d.N := Nat.cast_pos.mpr hn
  have hc' : (0:ℝ) < d.C := Nat.cast_pos.mpr hc
  have hs' : (0:ℝ) < S := Int.cast_pos.mpr hs
  rw [← min_add_add_left, le_min_iff]
  change _ - (raw d.y j:ℝ)/d.C ≤ _ ∧ _ - (raw d.y j:ℝ)/d.C ≤ _
  constructor
  · apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hn' hc') hs')
    field_simp
    apply le_of_mul_le_mul_left _ hs'
    linarith only [c]
  · apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hn' hc') hs')
    field_simp
    apply le_of_mul_le_mul_left _ hs'
    linarith only [a]

theorem trace_sound {Q : Line} {D : ℤ}
    (hd : d.header = true) (hb : b < d.B) (hij : i < j) (hj : j ≤ d.N)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (he : r*d.N = i+x)
    (hl : (L:ℝ)/d.M ≤ q) (hu : q ≤ (H:ℝ)/d.M) (hr : q ≤ r) (hr' : r ≤ 1)
    (hD : 0 < D) (hq : Q.val x = q*D)
    (h : trace d (prepare d.y) b s L H i Q D = true) : bound d b s j r q := by
  obtain ⟨hn,hw,hm,hc,_,_,_,_,_,_,hsize,_,_,hmono,_,hbs⟩ := of_decide_eq_true hd
  have hm' : (0:ℝ) < d.M := Nat.cast_pos.mpr hm
  have hD' : (0:ℝ) < D := Int.cast_pos.mpr hD
  have hq0 : 0 ≤ q := (div_nonneg (Nat.cast_nonneg _) hm'.le).trans hl
  have hq1 := hr.trans hr'
  have hy := source_val d hn hc (hij.trans_le hj) hx hx' he
  let S := D*(d.C:ℤ)
  let B := Q.times d.M
  let T := (((source d i).times D).sub (Q.times d.μ)).times d.W
  let R : Line := ⟨i*D,D⟩
  let w := (unit.band B (L*D) (H*D)).cut (R.sub (Q.times d.N))
  have hs : 0 < S := mul_pos hD (Int.natCast_pos.mpr hc)
  have heB : B.val x = q*d.M*D := by simp only [B,times_val,hq,Int.cast_natCast]; ring
  have hg : Holds w x := by
    refine ((holds_unit hx hx').band _ _ _ ?_ ?_).cut _ ?_
    · rw [heB,Int.cast_mul,Int.cast_natCast]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hm').mp hl) hD'.le
    · rw [heB,Int.cast_mul,Int.cast_natCast]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hm').mp hu) hD'.le
    · rw [sub_val,times_val,hq]
      simp only [Int.cast_natCast,R,Line.val,Int.cast_mul]
      linarith only [congrArg (fun z : ℝ => z*D) he,
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) d.N)) hD'.le]
  change (if w.empty then true else _) = true at h
  rw [hg.nonempty] at h
  simp only [Bool.false_eq_true,ite_false] at h
  obtain ⟨m,hmem,hf,hp⟩ := cell_found hm hc hD B (d.pay b s) hx hx' hg hq0 hq1 heB
  have hpass := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h m hmem)
  let P := (piece (d.pay b s) B D m).times d.C
  have hp' : P.val x = S*(d.C:ℝ)*interpolate d.M d.C (d.pay b s) q := by
    simp only [P,times_val,hp,S,Int.cast_mul,Int.cast_natCast]
    ring
  let z := interpolate d.N d.C d.y r - (d.μ:ℝ)/d.C*q
  have heT : T.val x = z*d.W*S := by
    have hc' : (0:ℝ) < d.C := Nat.cast_pos.mpr hc
    simp only [T,times_val,sub_val,hy,hq,z,S,Int.cast_mul,Int.cast_natCast]
    field_simp
  have hj' : j < d.y.size := hsize.symm ▸ Nat.lt_succ_iff.mpr hj
  rcases le_or_gt 0 z with hz|hz
  · have hu' : z ≤ 1 := by
      have ha := interp_anti (n := d.N) (C := d.C) (v := d.y) hn
        (fun i hi => scale_le d.C (hmono ⟨i,hi⟩))
      have ht := ha ⟨le_rfl,zero_le_one⟩ ⟨hq0.trans hr,hr'⟩ (hq0.trans hr)
      rw [show (0:ℝ) = (↑(0:ℕ):ℝ)/d.N by simp,interp_grid hn _ _ (Nat.zero_le _)] at ht
      exact (sub_le_self _ (mul_nonneg (d.lower hd) hq0)).trans
        (ht.trans (d.upper hd 0 (Nat.zero_le _)))
    obtain ⟨k,hk,hf',hv⟩ := cell_found hw hc hs T (d.env b s) hx hx' hf hz hu' heT
    exact test_values (P' := interpolate d.M d.C (d.pay b s) q)
      (V' := interpolate d.W d.C (d.env b s) (max z 0)) S P _ hs hn hc hij hj' hf' he hy hp'
      (by rw [max_eq_left hz]; exact hv) (List.all_eq_true.mp hpass.2 k hk)
  · have ht : T.val x < 0 := by
      rw [heT]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hz (Nat.cast_pos.mpr hw)) (Int.cast_pos.mpr hs)
    have hlt : min T.a (T.a+T.b) < 0 := Int.cast_lt_zero.mp ((T.bounds hx hx').1.trans_lt ht)
    have hh := hpass.1
    rw [ite_eq_left hlt] at hh
    have hh' := hf.cut (T.times (-1)) (by simp only [times_val,Int.cast_neg,Int.cast_one]; linarith)
    refine test_values (P' := interpolate d.M d.C (d.pay b s) q)
      (V' := interpolate d.W d.C (d.env b s) (max z 0)) S P ⟨0,0⟩ hs hn hc hij hj' hh' he hy hp' ?_ hh
    obtain ⟨side,hsd⟩ := d.envelope hw ((hbs ⟨b,hb⟩).1 s)
    rw [max_eq_right hz.le,← hsd,side.zero]
    simp [Line.val]

end
end WTAP.BinaryEnvelope.Sharp
