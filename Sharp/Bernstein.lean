module

public import Sharp.Kernel
public import Uniform.Frontier.BinarySuffix
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-! Clipping and polarization, including singleton and empty intervals. -/
namespace WTAP.BinaryEnvelope.Sharp
open BinarySuffix
noncomputable section

def Line.val (p : Line) (x : ℝ) : ℝ := p.a + p.b*x

@[simp] theorem times_val (p : Line) (k : ℤ) (x : ℝ) :
    (p.times k).val x = p.val x * k := by
  simp only [Line.val,Line.times,Int.cast_mul]
  ring

@[simp] theorem add_val (p : Line) (k : ℤ) (x : ℝ) :
    (p.add k).val x = p.val x + k := by
  simp only [Line.val,Line.add,Int.cast_add]
  ring

@[simp] theorem sub_val (p q : Line) (x : ℝ) :
    (p.sub q).val x = p.val x - q.val x := by
  simp only [Line.val,Line.sub,Int.cast_sub]
  ring

structure Holds (w : Window) (x : ℝ) : Prop where
  hd : 0 < w.d
  he : 0 < w.e
  hl : (w.l : ℝ) ≤ x*w.d
  hr : x*w.e ≤ (w.r : ℝ)

variable {w : Window} {x : ℝ}

theorem holds_unit (hx : 0 ≤ x) (hx' : x ≤ 1) : Holds unit x := by
   exact (show Holds ⟨0,1,1,1⟩ x from
    ⟨by decide,by decide,by simpa using hx,by simpa using hx'⟩)

theorem Holds.nonempty (hw : Holds w x) : w.empty = false := by
  have ha := mul_le_mul_of_nonneg_right hw.hl (Int.cast_pos.mpr hw.he : (0:ℝ) < w.e).le
  have hb := mul_le_mul_of_nonneg_right hw.hr (Int.cast_pos.mpr hw.hd : (0:ℝ) < w.d).le
  have h : (w.l:ℝ)*w.e ≤ (w.r:ℝ)*w.d := by linarith only [ha,hb]
  exact decide_eq_false (not_lt.mpr (by exact_mod_cast h : w.l*w.e ≤ w.r*w.d))

theorem Holds.cut (hw : Holds w x) (p : Line) (h : 0 ≤ p.val x) : Holds (w.cut p) x := by
  unfold Line.val at h
  unfold Window.cut
  split
  · next hb =>
      split
      · exact ⟨hb,hw.he,by simp only [Int.cast_neg]; linarith only [h],hw.hr⟩
      · exact hw
  · next hb =>
      split
      · next hb' =>
          split
          · exact ⟨hw.hd,by simpa using hb',hw.hl,by simp only [Int.cast_neg]; linarith only [h]⟩
          · exact hw
      · next hb' =>
          have he : p.b = 0 := by omega
          rw [he,Int.cast_zero,zero_mul,add_zero] at h
          rw [ite_eq_right (not_lt.mpr (by exact_mod_cast h : 0 ≤ p.a))]
          exact hw

theorem Holds.band (hw : Holds w x) (p : Line) (l h : ℤ)
    (hl : (l:ℝ) ≤ p.val x) (hh : p.val x ≤ h) : Holds (w.band p l h) x := by
  refine (hw.cut _ ?_).cut _ ?_
  · simpa only [add_val,Int.cast_neg,← sub_eq_add_neg] using sub_nonneg.mpr hl
  · simp only [Line.val,Int.cast_sub,Int.cast_neg]
    unfold Line.val at hh
    linarith only [hh]

theorem num_spec (p : Line) (u v : ℤ) (hv : 0 < v) :
    (num p u v : ℝ) = v*p.val (u/(v:ℝ)) := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  simp only [num,Line.val,Int.cast_add,Int.cast_mul]
  field_simp

def pair (A V : Line) (i j : ℕ) (k : ℝ) (x z : ℝ) : ℝ :=
  A.val x + A.val z + (i+x-j)*V.val z + (i+z-j)*V.val x - 2*k

theorem polar_sound (Y : Array ℤ) (i j : ℕ) (K : ℤ) (A V : Line)
    (hij : i < j) (hj : j < Y.size) (hK : 0 < K) {u v z t : ℤ} (hv : 0 < v) (ht : 0 < t)
    (h : polar Y (prepare Y) i K A V u v z t = true) :
    pair A V i j ((K:ℝ)*raw Y j) (u/(v:ℝ)) (z/(t:ℝ)) ≤ 0 := by
  have hc := sound Y (i+1) _ _ _ (mul_pos (mul_pos (mul_pos (by decide : (0:ℤ) < 2)
    hK) hv) ht) h j hij hj
  have hr := (Int.cast_le (R := ℝ)).mpr hc
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,
    num_spec _ _ _ hv,num_spec _ _ _ ht] at hr
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  apply le_of_mul_le_mul_left _ (mul_pos hv' ht')
  rw [pair,raw,Array.getElem?_eq_getElem hj,Option.getD_some,mul_zero]
  have hu : (v:ℝ)*(u/(v:ℝ)) = u := mul_div_cancel₀ _ hv'.ne'
  have hz : (t:ℝ)*(z/(t:ℝ)) = z := mul_div_cancel₀ _ ht'.ne'
  linarith only [hr,congrArg (fun r => r*t*V.val (z/(t:ℝ))) hu,
    congrArg (fun r => r*v*V.val (u/(v:ℝ))) hz]

private theorem combine (A V : Line) (i j : ℕ) (k a b t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : pair A V i j k a a ≤ 0) (hb : pair A V i j k b b ≤ 0)
    (hab : pair A V i j k a b ≤ 0) :
    let y := (1-t)*a+t*b
    A.val y + (i+y-j)*V.val y ≤ k := by
  dsimp only
  have hu := add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1-t)) ha)
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hb))
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (sub_nonneg.mpr ht')) ht) hab)
  simp only [pair,Line.val] at hu ⊢
  linarith only [hu]

theorem bern_sound (Y : Array ℤ) (i j : ℕ) (K : ℤ) (A V : Line)
    (hij : i < j) (hj : j < Y.size) (hK : 0 < K) (hw : Holds w x)
    (h : bern Y (prepare Y) i K A V w = true) :
    A.val x + (i+x-j)*V.val x ≤ (K:ℝ)*raw Y j := by
  simp only [bern,Bool.and_eq_true] at h
  have ha := polar_sound Y i j K A V hij hj hK hw.hd hw.hd h.1.1
  have hb := polar_sound Y i j K A V hij hj hK hw.he hw.he h.1.2
  have hab := polar_sound Y i j K A V hij hj hK hw.hd hw.he h.2
  let a := (w.l:ℝ)/w.d
  let b := (w.r:ℝ)/w.e
  have hl : a ≤ x := (div_le_iff₀ (Int.cast_pos.mpr hw.hd)).mpr hw.hl
  have hr : x ≤ b := (le_div_iff₀ (Int.cast_pos.mpr hw.he)).mpr hw.hr
  obtain ⟨t,ht,ht',he⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1-t)*a+t*b := by
    rcases (hl.trans hr).eq_or_lt with h'|h'
    · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
    · have hp := sub_pos.mpr h'
      refine ⟨(x-a)/(b-a),div_nonneg (sub_nonneg.mpr hl) hp.le,
        (div_le_one hp).mpr (by linarith),?_⟩
      field_simp
      ring
  rw [he]
  exact combine A V i j _ a b t ht ht' ha hb hab
end
end WTAP.BinaryEnvelope.Sharp
