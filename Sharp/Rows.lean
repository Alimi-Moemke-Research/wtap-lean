module

public import Sharp.Trace
public import Uniform.Frontier.BinaryKnots

@[expose] public section


/-! The three types of trace suffice at every real source.
The loop bounds are justified by the two source ordinates. -/
namespace WTAP.BinaryEnvelope.Sharp
open BinarySuffix
noncomputable section

variable {d : Data} {b i j L H : ℕ} {s : Bool} {x r q : ℝ}

private theorem to_strip (hm : 0 < d.M) (hn : 0 < d.N)
    {m : ℕ} (h : (m:ℝ)/d.M ≤ r) (he : r*d.N = i+x) (hx : x ≤ 1) :
    m*d.N ≤ (i+1)*d.M := by
  have hr : r ≤ (↑(i+1:ℕ):ℝ)/d.N := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn),he,Nat.cast_succ]
    exact add_le_add le_rfl hx
  exact_mod_cast (div_le_div_iff₀ (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)).mp (h.trans hr)

private theorem range_fixed (hm : 0 < d.M) (hc : 0 < d.C) (hW : 0 < d.W)
    (hμ : 0 < d.μ) (hl : (L:ℝ)/d.M ≤ q) (hu : q ≤ (H:ℝ)/d.M)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hmn : raw d.y (i+1) ≤ raw d.y i) {k : ℕ} (hk : k ≤ d.W)
    (he : (fixed d i k).val x = q*(((d.W:ℤ)*d.μ : ℤ):ℝ)) :
    k ∈ between (((d.M : ℤ)*d.W*raw d.y (i+1) - H*((d.W : ℤ)*d.μ))/(d.M*d.C : ℤ)).toNat
      (min d.W (((d.M : ℤ)*d.W*raw d.y i - L*((d.W : ℤ)*d.μ))/(d.M*d.C : ℤ)).toNat) := by
  have hD := mul_pos (Int.natCast_pos.mpr hm) (Int.natCast_pos.mpr hc)
  have ht : (0:ℝ) < (((d.W:ℤ)*d.μ : ℤ):ℝ) := Int.cast_pos.mpr (mul_pos (Int.natCast_pos.mpr hW) hμ)
  have hh := mul_le_mul_of_nonneg_right ((le_div_iff₀ (Nat.cast_pos.mpr hm)).mp hu) ht.le
  have hl' := mul_le_mul_of_nonneg_right ((div_le_iff₀ (Nat.cast_pos.mpr hm)).mp hl) ht.le
  have he' := congrArg (fun z : ℝ => z*d.M) he
  simp only [fixed,add_val,times_val,Int.cast_neg,Int.cast_mul,Int.cast_natCast] at hh hl' he'
  have hy := (source d i).bounds hx hx'
  simp only [source,add_sub_cancel, min_eq_right hmn,max_eq_left hmn] at hy
  unfold source at he'
  have ht' : (0:ℝ) ≤ d.W * (d.M:ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  apply mem_between
  · apply Int.toNat_le.mpr
    apply Int.ediv_le_of_le_mul hD
    apply (Int.cast_le (R := ℝ)).mp
    push_cast
    linarith only [hh,he',mul_le_mul_of_nonneg_right hy.1 ht']
  · refine le_min hk ?_
    have h : (k : ℤ) ≤ ((d.M : ℤ)*d.W*raw d.y i - L*((d.W : ℤ)*d.μ))/(d.M*d.C : ℤ) := by
      apply (Int.le_ediv_iff_mul_le hD).mpr
      apply (Int.cast_le (R := ℝ)).mp
      push_cast
      linarith only [hl',he',mul_le_mul_of_nonneg_right hy.2 ht']
    omega

theorem row_sound (hd : d.header = true) (hμ : 0 < d.μ) (hb : b < d.B)
    (hij : i < j) (hj : j ≤ d.N) (hx : 0 ≤ x) (hx' : x ≤ 1) (he : r*d.N = i+x)
    (hl : (L:ℝ)/d.M ≤ q) (hu : q ≤ (H:ℝ)/d.M) (hr : q ≤ r) (hr' : r ≤ 1)
    (hk : TestKnot d.M d.W (interpolate d.N d.C d.y r) ((d.μ:ℝ)/d.C) r q)
    (h : row d (prepare d.y) b s L H i = true) : bound d b s j r q := by
  obtain ⟨hn,hw,hm,hc,_,_,_,_,_,_,_,_,_,hmono,_⟩ := of_decide_eq_true hd
  have go : ∀ (Q : Line) (D : ℤ), 0 < D → Q.val x = q*D →
      trace d (prepare d.y) b s L H i Q D = true → bound d b s j r q :=
    fun _ _ => trace_sound hd hb hij hj hx hx' he hl hu hr hr'
  have hle := to_strip hm hn (hl.trans hr) he hx'
  simp only [row,hle,ite_true,Bool.and_eq_true] at h
  have hm' : (0:ℝ) < d.M := Nat.cast_pos.mpr hm
  have knot (m : ℕ) (heq : q = (m:ℝ)/d.M) : bound d b s j r q := by
    rw [heq,div_le_div_iff_of_pos_right hm'] at hl hu
    have hg := to_strip hm hn (heq.symm.le.trans hr) he hx'
    have hmem := mem_between (Nat.cast_le.mp hl) (le_min (Nat.cast_le.mp hu)
      ((Nat.le_div_iff_mul_le hn).mpr hg))
    apply go ⟨m,0⟩ d.M (Int.natCast_pos.mpr hm) _ (List.all_eq_true.mp h.1.2 m hmem)
    simp [Line.val,heq,hm'.ne']
  rcases hk with hq|hq|⟨m,_,hq⟩|⟨k,hk,hq⟩
  · exact knot 0 (by simpa using hq)
  · apply go ⟨i,1⟩ d.N (Int.natCast_pos.mpr hn) _ h.1.1
    simp [Line.val,hq,he]
  · exact knot m hq
  · have eq : (fixed d i k).val x = q*(((d.W:ℤ)*d.μ : ℤ):ℝ) := by
      have hw' : (0:ℝ) < d.W := Nat.cast_pos.mpr hw
      have hc' : (0:ℝ) < d.C := Nat.cast_pos.mpr hc
      have hmμ : (0:ℝ) < d.μ := Int.cast_pos.mpr hμ
      simp only [fixed,add_val,times_val,source_val d hn hc (hij.trans_le hj) hx hx' he,
        Int.cast_neg,Int.cast_mul,Int.cast_natCast,hq]
      field_simp
      ring
    exact go _ _ (mul_pos (Int.natCast_pos.mpr hw) hμ) eq
      (List.all_eq_true.mp h.2 k (range_fixed hm hc hw hμ hl hu hx hx' (hmono ⟨i,hij.trans_le hj⟩) hk eq))

end
end WTAP.BinaryEnvelope.Sharp
