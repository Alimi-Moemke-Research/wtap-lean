module

public import Taper.Spec
public import Taper.Boundary
public import Taper.Price

@[expose] public section

/-!
# From integer edges to an activation interval

The vertical edges keep the activation mass fixed, while the slanted edge
follows the chord joining successive values of the potential. Its argument
increases in the opposite direction to activation mass.
-/
noncomputable section
namespace WTAP.Taper

open BinaryEnvelope
variable {d : Params} {y w p m : Nat}

/-- Every activation knot is also a knot of the potential. -/
theorem curve_ordinate (hd : Base d) (y : Nat) (hm : m ≤ d.M) :
    curve d y ((m:ℝ)/d.M) = (ordinate d y m : ℝ)/d.C := by
  have he : d.M * (d.N / d.M) = d.N := Nat.mul_div_cancel' hd.hd
  have hi : m * (d.N / d.M) ≤ d.N := (Nat.mul_le_mul_right _ hm).trans he.le
  have hx : (m:ℝ)/d.M = ((m * (d.N / d.M) : Nat) : ℝ)/d.N := by
    rw [div_eq_div_iff (Nat.cast_pos.mpr hd.hm).ne' (Nat.cast_pos.mpr hd.hn).ne']
    exact_mod_cast (show m*d.N = m*(d.N/d.M)*d.M by
      rw [mul_assoc, mul_comm (d.N/d.M), he])
  rw [hx,curve,grid_knot hd.hn d.C y hi,ordinate]

private theorem pos_eq (hd : Base d) (hm : m ≤ d.M) (s : Nat) :
    arg d (pos d m s) = (s:ℝ)/d.C - (d.μ:ℝ)/d.C * ((m:ℝ)/d.M) := by
  have hc : (d.C:ℝ) ≠ 0 := (Nat.cast_pos.mpr hd.hc).ne'
  have hM : (d.M:ℝ) ≠ 0 := (Nat.cast_pos.mpr hd.hm).ne'
  have hw : (d.W:ℝ) ≠ 0 := (Nat.cast_pos.mpr hd.hw).ne'
  simp only [arg,pos,shift,Nat.cast_mul,Nat.cast_add,Nat.cast_sub hm]
  field_simp
  ring

private theorem lin_arg (d : Params) (t a b : ℝ) :
    arg d (mix t a b) = mix t (arg d a) (arg d b) := by
  unfold mix arg
  ring

private theorem mix_const_eq (t a : ℝ) : mix t a a = a := by
  unfold mix
  ring

private theorem mix_minus_eq (t a b c : ℝ) :
    mix t (a-c) (b-c) = mix t a b - c := by
  unfold mix
  ring

private theorem mix_reverse_eq (t a b : ℝ) : mix (1-t) b a = mix t a b := by
  unfold mix
  ring

private theorem between {a b s : ℝ} (ha : a ≤ s) (hb : s ≤ b) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, mix t a b = s := by
  have h : Continuous (fun t => mix t a b) :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  apply intermediate_value_Icc zero_le_one h.continuousOn
  simpa only [mix,sub_zero,sub_self,zero_mul,one_mul,zero_add,add_zero] using
    (show s ∈ Set.Icc a b from ⟨ha,hb⟩)

/-- The vertical test extends to arbitrarily small arguments. Below the
endpoint value, no admissible source can meet the threshold. -/
theorem vertical (hd : Base d) (hy : Row d y) (hm : m ≤ d.M)
    (h : EdgeOK d y w (vert d y p m)) (t : ℝ)
    (ht : t+(d.μ:ℝ)/d.C*((m:ℝ)/d.M) ≤ curve d y ((m:ℝ)/d.M)) :
    Good (curve d y) (t+(d.μ:ℝ)/d.C*((m:ℝ)/d.M)) (env d w t) ((knot p m : ℝ)/d.C) := by
  rcases lt_or_ge (t+(d.μ:ℝ)/d.C*((m:ℝ)/d.M)) (curve d y 1) with hlo|hlo
  · refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),?_⟩
    intro r hr u hu hsrc
    exact False.elim (hlo.not_ge ((hy.anti hr ⟨zero_le_one,le_rfl⟩ hr.2).trans hsrc))
  have hend : curve d y 1 = (knot y d.N : ℝ)/d.C := by
    have hg := grid_knot hd.hn d.C y (le_refl d.N)
    rwa [div_self (Nat.cast_pos.mpr hd.hn : (0:ℝ)<d.N).ne'] at hg
  have hs : ((knot y d.N - 1 : Nat):ℝ)/d.C ≤ curve d y 1 := by
    rw [hend]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg _)
  rw [curve_ordinate hd y hm] at ht
  obtain ⟨θ,hθ,eq⟩ := between (hs.trans hlo) ht
  have hh := h θ hθ
  simp only [vert,lin_arg,pos_eq hd hm,mix_minus_eq,eq,add_sub_cancel_right,
    mix_const_eq] at hh
  exact hh

/-- The order on the slanted edge is reversed to recover the usual
increasing order of activation knots. -/
theorem slanted (hd : Base d) (hm : m+1 ≤ d.M)
    (h : EdgeOK d y w (slant d y p m)) (θ : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    Good (curve d y)
      (mix θ (curve d y ((m:ℝ)/d.M)) (curve d y (((m+1:Nat):ℝ)/d.M)))
      (env d w (mix θ (curve d y ((m:ℝ)/d.M) - (d.μ:ℝ)/d.C*((m:ℝ)/d.M))
        (curve d y (((m+1:Nat):ℝ)/d.M) - (d.μ:ℝ)/d.C*(((m+1:Nat):ℝ)/d.M))))
      (mix θ ((knot p m : ℝ)/d.C) ((knot p (m+1) : ℝ)/d.C)) := by
  have hm' := (Nat.le_succ m).trans hm
  have hh := h (1-θ) ⟨sub_nonneg.mpr hθ.2,sub_le_self _ hθ.1⟩
  rw [curve_ordinate hd y hm',curve_ordinate hd y hm]
  simpa only [slant,mix_reverse_eq,lin_arg,pos_eq hd hm',pos_eq hd hm] using hh

/-- The two vertical edges and the slanted edge suffice for the entire
bonus test. The leftmost interval uses the separate zero-mass bound. -/
theorem step_bonus (hd : Base d) (hy : Row d y) (hV : ∀ t, 0 ≤ env d w t)
    (hm : m+1 ≤ d.M)
    (hL : if m=0 then (∀ t≤1, Good (curve d y) t (env d w t) 0)
          else EdgeOK d y w (vert d y p m))
    (hp0 : knot p 0 = 0)
    (hR : EdgeOK d y w (vert d y p (m+1))) (hS : EdgeOK d y w (slant d y p m))
    {θ r u : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) 1)
    (hqr : mix θ ((m:ℝ)/d.M) (((m+1:Nat):ℝ)/d.M) ≤ r) (hu : u ∈ Set.Icc r 1) :
    curve d y r - curve d y u ≤
      (u-r) * env d w (curve d y r - (d.μ:ℝ)/d.C * mix θ ((m:ℝ)/d.M) (((m+1:Nat):ℝ)/d.M)) +
      mix θ ((knot p m : ℝ)/d.C) ((knot p (m+1) : ℝ)/d.C) := by
  have hc : ContinuousOn (curve d y) (Set.Icc (0:ℝ) 1) := interp_cont hd.hn _ _
  have cv : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (curve d y) := convex hd.hn hy.convex
  have hμ : 0 < (d.μ:ℝ)/d.C := div_pos (Nat.cast_pos.mpr hd.hμ) (Nat.cast_pos.mpr hd.hc)
  have hlo : 0 ≤ (m:ℝ)/d.M := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hhi : ((m+1:Nat):ℝ)/d.M ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hd.hm)).mpr (Nat.cast_le.mpr hm)
  have hlt : (m:ℝ)/d.M < ((m+1:Nat):ℝ)/d.M :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self m)) (Nat.cast_pos.mpr hd.hm)
  refine boundary hc cv hy.zero hy.anti hμ hV hlo hlt hhi ?_ (vertical hd hy hm hR)
    (slanted hd hm hS) hθ hqr hu
  split at hL
  · next he =>
      subst m
      simp only [Nat.cast_zero,zero_div,mul_zero,add_zero,hy.zero,hp0]
      exact hL
  · exact vertical hd hy ((Nat.le_succ m).trans hm) hL

end WTAP.Taper
end

#print axioms WTAP.Taper.step_bonus
