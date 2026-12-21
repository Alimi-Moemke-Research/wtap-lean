module

public import Taper.EdgeBound
public import Taper.Rate
public import Taper.Bundle
public import Taper.ScanSound

@[expose] public section

/-!
# Continuous inequalities on a tested activation interval

Select a cell of the bonus mesh containing the activation mass. Its two
vertical edges and its slanted edge give the bonus bound. The rate check
gives the other term in the minimum. The last cell also covers the right
endpoint of the tested interval.
-/
noncomputable section
namespace WTAP.Taper

open BinaryEnvelope BinaryEnvelope.Packed Grid
variable {d : Params} {y w p L H cap : Nat}

/-- The envelope remains nonnegative even past its last knot, since the
last linear piece extrapolates with nonnegative slope. -/
theorem env_nonneg (hd : Base d) (hv : MonotoneOn (env d w) (Set.Iic 1)) (t : ℝ) :
    0 ≤ env d w t := by
  let i := cell d.W (max t 0)
  have hi : i < d.W := cell_lt hd.hw _
  have top (j : Nat) (hj : j ≤ d.W) : point d.W j ∈ Set.Iic (1:ℝ) := by
    change (j:ℝ)/d.W ≤ 1
    exact (div_le_one (Nat.cast_pos.mpr hd.hw)).mpr (Nat.cast_le.mpr hj)
  have grid (j : Nat) (hj : j ≤ d.W) :
      env d w (point d.W j) = entry d.C (decode w (d.W+1)) j := by
    rw [env,max_eq_left (point_nonneg _ _)]
    exact interp_grid hd.hw _ _ hj
  have hm := hv (top i hi.le) (top (i+1) hi) (point_mono d.W (Nat.le_succ i))
  rw [grid i hi.le,grid _ hi] at hm
  have hpos : 0 ≤ entry d.C (decode w (d.W+1)) i := by
    rw [entry_knot _ _ hi.le]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hw := weight_nonneg d.W (le_max_right t 0)
  unfold env interpolate interpolant
  unfold i at hpos hm
  linarith only [hpos,mul_le_mul_of_nonneg_left hm hw]

private theorem choose_cell {M : Nat} (hM : 0 < M) (hLH : L < H) {q : ℝ}
    (hl : (L:ℝ)/M ≤ q) (hu : q ≤ (H:ℝ)/M) :
    ∃ m : Nat, L ≤ m ∧ m < H ∧ ∃ θ ∈ Set.Icc (0:ℝ) 1, q*M = (m:ℝ)+θ := by
  have hMp : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have h₀ : (L:ℝ) ≤ q*M := (div_le_iff₀ hMp).mp hl
  have h₁ : q*M ≤ (H:ℝ) := (le_div_iff₀ hMp).mp hu
  rcases h₁.eq_or_lt with he|hlt
  · refine ⟨H-1,by omega,by omega,1,⟨zero_le_one,le_rfl⟩,?_⟩
    rwa [← Nat.cast_succ, show (H-1).succ = H by omega]
  have hq : 0 ≤ q*M := (Nat.cast_nonneg _).trans h₀
  refine ⟨⌊q*M⌋₊,Nat.le_floor h₀,(Nat.floor_lt hq).mpr hlt,q*M-⌊q*M⌋₊,
    ⟨sub_nonneg.mpr (Nat.floor_le hq),?_⟩,by ring⟩
  linarith only [Nat.lt_floor_add_one (q*(M:ℝ))]

private theorem bonus_value (hd : Base d) (p : Nat) {m : Nat} (hm : m < cap) (hcap : cap ≤ d.M)
    {q θ : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) 1) (hx : q*d.M = (m:ℝ)+θ) :
    interpolate d.M d.C (decode p (cap+1)) q =
      mix θ ((knot p m : ℝ)/d.C) ((knot p (m+1) : ℝ)/d.C) := by
  rw [interp_cell hd.hm _ _ (hm.trans_le hcap) hθ.1 hθ.2 hx,
    entry_knot _ _ hm.le,entry_knot _ _ hm]
  rfl

theorem interval (hd : Base d) (hy : Row d y) (hw : knot w 0 = 0) (hp : knot p 0 = 0)
    (hv : MonotoneOn (env d w) (Set.Iic 1)) (hmid : midCheck d.W d.C w = true)
    (hrate : rateCheck d.N d.C d.μ y = true)
    (hz : L = 0 → zeroCheck d.N d.W d.C y w = true)
    (ht : Tested d y w p L H) (hH : H ≤ cap) (hcap : cap ≤ d.M) (hLH : L < H)
    (q r a : ℝ) (hl : (L:ℝ)/d.M ≤ q) (hu : q ≤ (H:ℝ)/d.M) (hr : q ≤ r)
    (ha : 0 < a) (he : r+a ≤ 1) :
    BinaryEnvelope.drop (curve d y) ((d.μ:ℝ)/d.C) (interpolate d.M d.C (decode p (cap+1)) q) r a ≤
      a * env d w (curve d y r - (d.μ:ℝ)/d.C * q) := by
  have hq : 0 ≤ q := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hl
  have hru : r ≤ r+a := le_add_of_nonneg_right ha.le
  have hμ := rate_sound hd.hn hd.hw hd.hc hy.convex hy.anti hy.zero hv hrate hmid
    q r (r+a) hq hr hru he
  change curve d y r - curve d y (r+a) ≤
    (r+a-r) * ((d.μ:ℝ)/d.C + env d w (curve d y r - (d.μ:ℝ)/d.C * q)) at hμ
  rw [add_sub_cancel_left] at hμ
  obtain ⟨m,hmL,hmH,θ,hθ,hx⟩ := choose_cell hd.hm hLH hl hu
  have hmix : mix θ ((m:ℝ)/d.M) (((m+1:Nat):ℝ)/d.M) = q := by
    have hM : (d.M:ℝ) ≠ 0 := (Nat.cast_pos.mpr hd.hm).ne'
    rw [mix,Nat.cast_succ]
    field_simp
    linarith only [hx]
  obtain ⟨left,⟨_,right⟩,⟨_,sl⟩⟩ := ht m hmL hmH
  have hL : if m=0 then (∀ t≤1, Good (curve d y) t (env d w t) 0)
            else EdgeOK d y w (vert d y p m) := by
    split
    · exact zero_sound hd.hn hd.hw hd.hc hy.convex hy.anti hy.zero hv (hz (by omega))
    · obtain ⟨_,hs⟩ := left (by omega)
      exact scan_sound hd hy hw hs
  have hb := step_bonus hd hy (env_nonneg hd hv) (hmH.trans_le (hH.trans hcap)) hL hp
    (scan_sound hd hy hw right) (scan_sound hd hy hw sl) hθ (hmix.le.trans hr)
    (show r+a ∈ Set.Icc r 1 from ⟨hru,he⟩)
  rw [hmix,add_sub_cancel_left] at hb
  rw [BinaryEnvelope.drop,bonus_value hd p (hmH.trans_le hH) hcap hθ hx]
  cases le_total ((d.μ:ℝ)/d.C * a) (mix θ ((knot p m : ℝ)/d.C) ((knot p (m+1) : ℝ)/d.C)) with
  | inl h => rw [min_eq_left h]; linarith only [hμ]
  | inr h => rw [min_eq_right h]; exact sub_le_iff_le_add.mpr hb

/-- The closed interval may degenerate to a single activation knot. In
that case a single vertical test gives the required bonus bound. -/
theorem closed_interval (hd : Base d) (hy : Row d y) (hw : knot w 0 = 0) (hp : knot p 0 = 0)
    (hv : MonotoneOn (env d w) (Set.Iic 1)) (hmid : midCheck d.W d.C w = true)
    (hrate : rateCheck d.N d.C d.μ y = true)
    (hz : L = 0 → zeroCheck d.N d.W d.C y w = true)
    (ht : Tested d y w p L H) (hH : H ≤ cap) (hcap : cap ≤ d.M)
    (hsingle : L = H → Exam d y w (vert d y p L))
    (q r a : ℝ) (hl : (L:ℝ)/d.M ≤ q) (hu : q ≤ (H:ℝ)/d.M) (hr : q ≤ r)
    (ha : 0 < a) (he : r+a ≤ 1) :
    BinaryEnvelope.drop (curve d y) ((d.μ:ℝ)/d.C) (interpolate d.M d.C (decode p (cap+1)) q) r a ≤
      a * env d w (curve d y r - (d.μ:ℝ)/d.C * q) := by
  have hLH : L ≤ H := Nat.cast_le.mp
    ((div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hd.hm)).mp (hl.trans hu))
  rcases hLH.eq_or_lt with heq|hlt
  · subst H
    obtain ⟨_,hs⟩ := hsingle rfl
    have hq := le_antisymm hu hl
    subst q
    have hq₀ : 0 ≤ (L:ℝ)/d.M := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hru : r ≤ r+a := le_add_of_nonneg_right ha.le
    have hμ := rate_sound hd.hn hd.hw hd.hc hy.convex hy.anti hy.zero hv hrate hmid
      ((L:ℝ)/d.M) r (r+a) hq₀ hr hru he
    change curve d y r - curve d y (r+a) ≤
      (r+a-r) * ((d.μ:ℝ)/d.C + env d w (curve d y r - (d.μ:ℝ)/d.C * ((L:ℝ)/d.M))) at hμ
    rw [add_sub_cancel_left] at hμ
    have hrr : r ∈ Set.Icc (0:ℝ) 1 := ⟨hq₀.trans hr,hru.trans he⟩
    have hh := vertical hd hy (hH.trans hcap) (scan_sound hd hy hw hs)
      (curve d y r - (d.μ:ℝ)/d.C * ((L:ℝ)/d.M)) (by
        rw [sub_add_cancel]
        exact hy.anti ⟨hq₀,hr.trans hrr.2⟩ hrr hr)
    rw [sub_add_cancel] at hh
    have hb := hh.2 r hrr (r+a) ⟨hru,he⟩ le_rfl
    rw [add_sub_cancel_left] at hb
    rw [BinaryEnvelope.drop,interp_grid hd.hm _ _ (hH.trans hcap),entry_knot _ _ hH]
    rcases le_total ((d.μ:ℝ)/d.C * a) ((knot p L:ℝ)/d.C) with h|h
    · rw [min_eq_left h]
      linarith only [hμ]
    · rw [min_eq_right h]
      exact sub_le_iff_le_add.mpr hb
  · exact interval hd hy hw hp hv hmid hrate hz ht hH hcap hlt q r a hl hu hr ha he

end WTAP.Taper
end

#print axioms WTAP.Taper.interval

#print axioms WTAP.Taper.closed_interval
