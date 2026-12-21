module

public import Taper.Convex
public import Taper.Point
public import Sharp.Packed

@[expose] public section

/-!
# Rate checks for convex potential rows

The slope of a cell supplies a supporting line to all later targets.
Monotonicity lets us evaluate an envelope at the cell's right endpoint.
For the repair cap the envelope is needed only at its midpoint. For zero
activation we use exact integer interpolation in the envelope row.
-/
namespace WTAP.Taper

open BinaryEnvelope BinaryEnvelope.Packed Grid

/-- Either μ alone pays the entire drop, or the envelope argument remains
at least one half and an additional 3/10 suffices. -/
def rateCheck (N C μ y : Nat) : Bool :=
  allRows (fun i =>
    let j := Nat.add i 1
    let a := Nat.mul N (lane y i)
    let b := Nat.mul N (lane y j)
    let c := Nat.add μ b
    Nat.ble a c ||
      (Nat.ble (Nat.mul 10 a) (Nat.add (Nat.mul 10 c) (Nat.mul 3 C)) &&
       Nat.ble (Nat.add (Nat.mul N C) (Nat.mul (Nat.mul 2 μ) j)) (Nat.mul 2 b))) N

/-- Bounding the knot just to the left also works with an odd number of cells. -/
def midCheck (W C w : Nat) : Bool :=
  Nat.ble (Nat.mul 3 C) (Nat.mul 10 (lane w (Nat.div W 2)))

/-- The envelope at x/C, scaled by C². -/
def envNum (W C w x : Nat) : Nat :=
  let z := Nat.mul W x
  let j := Nat.div z C
  let t := Nat.mod z C
  Nat.add (Nat.mul (Nat.sub C t) (lane w j))
    (Nat.mul t (lane w (Nat.add j 1)))

/-- Test the drop rate against the envelope at every right knot. -/
def zeroCheck (N W C y w : Nat) : Bool :=
  allRows (fun i =>
    let b := lane y (Nat.add i 1)
    let d := Nat.mul C N
    Nat.ble (Nat.mul d (lane y i)) (Nat.add (Nat.mul d b) (envNum W C w b))) N

noncomputable section
set_option maxHeartbeats 600000

abbrev potRow (N C y : ℕ) := interpolate N C (decode y (N+1))
abbrev envRow (W C w : ℕ) (t : ℝ) := interpolate W C (decode w (W+1)) (max t 0)

variable {N W C μ y w wmin i x : ℕ}

private theorem digit (C y n i : ℕ) (hi : i < n) :
    entry C (decode y n) i = (lane y i:ℝ)/C := by
  change ((raw (decode y n) i:ℤ):ℝ)/C = _
  rw [raw_decode _ _ _ hi,Int.cast_natCast]

private theorem knotValue (hn : 0 < N) (C y : ℕ) (hi : i ≤ N) :
    potRow N C y ((i:ℝ)/N) = (lane y i:ℝ)/C :=
  (interp_grid hn _ _ hi).trans (digit _ _ _ _ (by omega))

private theorem knotUpper (hn : 0 < N) (hi : i ≤ N) :
    (i:ℝ)/N ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hi)

private theorem nextPoint (hn : 0 < N) {r : ℝ} (hr : r ≤ 1) :
    r ≤ ((cell N r + 1:ℕ):ℝ)/N := by
  change r ≤ point N (cell N r+1)
  rw [point_succ]
  have h := mul_le_mul_of_nonneg_right (weight_le_one hn hr)
    (show (0:ℝ) ≤ 1/N from div_nonneg zero_le_one (Nat.cast_nonneg _))
  linarith only [coord hn r,h]

private theorem cellDrop (hn : 0 < N) (hcurved : Curved N C (decode y (N+1)))
    {r u : ℝ} (hr : 0 ≤ r) (hru : r ≤ u) (hu : u ≤ 1) :
    potRow N C y r - potRow N C y u ≤ (u-r)*rate N C (decode y (N+1)) (cell N r) := by
  have ht := tangent hn hcurved (cell_lt hn r)
    (show u ∈ Set.Icc (0:ℝ) 1 from ⟨hr.trans hru,hu⟩)
  unfold potRow
  rw [on_cell hn _ _ r]
  linarith only [ht]

private theorem rateEq (N C y : ℕ) (hi : i < N) :
    rate N C (decode y (N+1)) i = N*((lane y i:ℝ)/C-(lane y (i+1):ℝ)/C) := by
  rw [rate,digit _ _ _ _ (by omega),digit _ _ _ _ (by omega)]

private theorem envKnot (hw : 0 < W) (C w : ℕ) (hi : i ≤ W) :
    envRow W C w ((i:ℝ)/W) = (lane w i:ℝ)/C := by
  rw [envRow,max_eq_left (div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg W))]
  exact knotValue hw C w hi

private theorem midValue (hw : 0 < W) (hc : 0 < C)
    (hmono : MonotoneOn (envRow W C w) (Set.Iic 1)) (hmid : midCheck W C w = true) :
    (3:ℝ)/10 ≤ envRow W C w (1/2) := by
  have hq : (↑(W/2:ℕ):ℝ)/W ≤ 1/2 := by
    have hu : (↑(W/2:ℕ):ℝ)*2 ≤ W := by exact_mod_cast Nat.div_mul_le_self W 2
    exact (div_le_div_iff₀ (Nat.cast_pos.mpr hw) (by norm_num : (0:ℝ)<2)).mpr
      (by linarith only [hu])
  have h := hmono (knotUpper hw (Nat.div_le_self W 2))
    (by change (1:ℝ)/2 ≤ 1; norm_num) hq
  rw [envKnot hw _ _ (Nat.div_le_self W 2)] at h
  have hm : 3*(C:ℝ) ≤ 10*(lane w (W/2):ℝ) := by
    exact_mod_cast (show 3*C ≤ 10*lane w (W/2) from Nat.le_of_ble_eq_true hmid)
  exact le_trans ((div_le_div_iff₀ (by norm_num : (0:ℝ)<10)
    (Nat.cast_pos.mpr hc)).mpr (by linarith only [hm])) h

private theorem envNonneg (hw : 0 < W) (C w : ℕ)
    (hmono : MonotoneOn (envRow W C w) (Set.Iic 1)) (t : ℝ) (ht : t ≤ 1) :
    0 ≤ envRow W C w t := by
  have h := envKnot hw C w (Nat.zero_le W)
  rw [Nat.cast_zero,zero_div] at h
  have hh : 0 ≤ envRow W C w 0 := h.ge.trans' (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rcases le_total t 0 with ht'|ht'
  · simpa only [envRow,max_eq_right ht',max_self] using hh
  · exact hh.trans (hmono (show (0:ℝ) ≤ 1 from zero_le_one) ht ht')

private theorem capCell (hn : 0 < N) (hw : 0 < W) (hc : 0 < C)
    (hanti : AntitoneOn (potRow N C y) (Set.Icc (0:ℝ) 1)) (hz : potRow N C y 0 = 1)
    (hmono : MonotoneOn (envRow W C w) (Set.Iic 1))
    (hrate : rateCheck N C μ y = true) (hmid : midCheck W C w = true)
    {q r : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r) (hr : r ≤ 1) :
    rate N C (decode y (N+1)) (cell N r) ≤
      (μ:ℝ)/C + envRow W C w (potRow N C y r - (μ:ℝ)/C*q) := by
  let i := cell N r
  let j := i+1
  have hi : i < N := cell_lt hn _
  have hj : j ≤ N := hi
  have hh := allRows_sound hrate i hi
  have hjr : r ≤ (j:ℝ)/N := nextPoint hn hr
  have hyr := hanti (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
    ⟨hq.trans hqr,hr⟩ (hq.trans hqr)
  have hc' : (0:ℝ)<C := Nat.cast_pos.mpr hc
  have hn' : (0:ℝ)<N := Nat.cast_pos.mpr hn
  have hμ : 0 ≤ (μ:ℝ)/C := div_nonneg (Nat.cast_nonneg _) hc'.le
  have hu : potRow N C y r - (μ:ℝ)/C*q ≤ 1 :=
    (sub_le_self _ (mul_nonneg hμ hq)).trans (hyr.trans hz.le)
  rw [rateEq N C y hi]
  rcases Bool.or_eq_true_iff.mp hh with h|h
  · have hs : (N:ℝ)*lane y i ≤ (μ:ℝ)+N*(lane y j:ℝ) := by
      exact_mod_cast (show N*lane y i ≤ μ+N*lane y j from Nat.le_of_ble_eq_true h)
    apply le_trans _ (le_add_of_nonneg_right (envNonneg hw C w hmono _ hu))
    change (N:ℝ)*((lane y i:ℝ)/C - (lane y j:ℝ)/C) ≤ (μ:ℝ)/C
    field_simp
    linarith only [hs]
  · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    have hs : 10*(N*lane y i:ℝ) ≤ 10*((μ:ℝ)+N*(lane y j:ℝ))+3*C := by
      exact_mod_cast (show 10*(N*lane y i) ≤ 10*(μ+N*lane y j)+3*C from Nat.le_of_ble_eq_true h₁)
    have hl : (N:ℝ)*C+2*μ*j ≤ 2*(N*lane y j:ℝ) := by
      exact_mod_cast (show N*C+2*μ*j ≤ 2*(N*lane y j) from Nat.le_of_ble_eq_true h₂)
    have hz' : 1/2 ≤ (lane y j:ℝ)/C - (μ:ℝ)/C*((j:ℝ)/N) := by
      field_simp
      linarith only [hl]
    have hy := hanti ⟨hq.trans hqr,hr⟩
      ⟨div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg N),knotUpper hn hj⟩ hjr
    rw [knotValue hn C y hj] at hy
    have hh' : 1/2 ≤ potRow N C y r - (μ:ℝ)/C*q :=
      hz'.trans (sub_le_sub hy (mul_le_mul_of_nonneg_left (hqr.trans hjr) hμ))
    have hm := (midValue hw hc hmono hmid).trans (hmono (hh'.trans hu) hu hh')
    apply le_trans _ (add_le_add_right hm ((μ:ℝ)/C))
    change (N:ℝ)*((lane y i:ℝ)/C - (lane y j:ℝ)/C) ≤ (μ:ℝ)/C + 3/10
    field_simp
    linarith only [hs]

/-- The repair cap holds throughout the continuous simplex 0 ≤ q ≤ r ≤ u ≤ 1. -/
theorem rate_sound (hn : 0 < N) (hw : 0 < W) (hc : 0 < C)
    (hcurved : Curved N C (decode y (N+1)))
    (hanti : AntitoneOn (potRow N C y) (Set.Icc (0:ℝ) 1)) (hz : potRow N C y 0 = 1)
    (hmono : MonotoneOn (envRow W C w) (Set.Iic 1))
    (hrate : rateCheck N C μ y = true) (hmid : midCheck W C w = true) :
    ∀ q r u : ℝ, 0 ≤ q → q ≤ r → r ≤ u → u ≤ 1 →
      potRow N C y r - potRow N C y u ≤
        (u-r)*((μ:ℝ)/C + envRow W C w (potRow N C y r - (μ:ℝ)/C*q)) := by
  intro q r u hq hqr hru hu
  exact (cellDrop hn hcurved (hq.trans hqr) hru hu).trans
    (mul_le_mul_of_nonneg_left
      (capCell hn hw hc hanti hz hmono hrate hmid hq hqr (hru.trans hu))
      (sub_nonneg.mpr hru))

private theorem envNum_end (W C w : ℕ) (hc : 0 < C) :
    envNum W C w C = C*lane w W := by
  change (C-W*C%C)*lane w (W*C/C)+W*C%C*lane w (W*C/C+1) = _
  rw [Nat.mul_div_cancel _ hc,Nat.mul_mod_left,zero_mul,add_zero,Nat.sub_zero]

private theorem eval_num (hw : 0 < W) (hc : 0 < C) (w : ℕ) (hx : x ≤ C) :
    (envNum W C w x:ℝ) = (C:ℝ)*C*envRow W C w ((x:ℝ)/C) := by
  have hc' : (0:ℝ)<C := Nat.cast_pos.mpr hc
  rcases hx.eq_or_lt with h|h
  · subst x
    have hh := envKnot hw C w (le_refl W)
    rw [div_self (Nat.cast_pos.mpr hw : (0:ℝ)<W).ne'] at hh
    rw [envNum_end W C w hc,div_self hc'.ne',hh,Nat.cast_mul]
    field_simp
  let j := W*x/C
  let t := W*x%C
  have hj : j < W := Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_comm C W]
    exact Nat.mul_lt_mul_of_pos_left h hw)
  have ht : t<C := Nat.mod_lt _ hc
  have he : (x:ℝ)/C * W = (j:ℝ)+(t:ℝ)/C := by
    have hd : (t:ℝ)+C*(j:ℝ) = (W:ℝ)*x := by
      exact_mod_cast (show t+C*j=W*x from Nat.mod_add_div _ _)
    field_simp
    linarith only [hd]
  rw [envRow,max_eq_left (div_nonneg (Nat.cast_nonneg _) hc'.le),
    interp_cell hw C _ hj (div_nonneg (Nat.cast_nonneg t) hc'.le)
      ((div_le_one hc').mpr (Nat.cast_le.mpr ht.le)) he,
    digit _ _ _ _ (by omega),digit _ _ _ _ (by omega)]
  change ((((C-t)*lane w j+t*lane w (j+1)):ℕ):ℝ) = _
  push_cast [Nat.cast_sub ht.le]
  field_simp

private theorem envNum_mono (hw : 0 < W) (hc : 0 < C) (hx : x ≤ C)
    (hle : ∀ j ≤ W, lane wmin j ≤ lane w j) :
    envNum W C wmin x ≤ envNum W C w x := by
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [envNum_end W C wmin hc,envNum_end W C w hc]
    exact Nat.mul_le_mul_left _ (hle _ le_rfl)
  have hj : W*x/C < W := Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_comm C W]
    exact Nat.mul_lt_mul_of_pos_left h hw)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (hle _ hj.le))
    (Nat.mul_le_mul_left _ (hle _ hj))

private theorem zero_impl (hn : 0 < N) (hw : 0 < W) (hc : 0 < C)
    (hcurved : Curved N C (decode y (N+1)))
    (hanti : AntitoneOn (potRow N C y) (Set.Icc (0:ℝ) 1)) (hz : potRow N C y 0 = 1)
    (hmono : MonotoneOn (envRow W C w) (Set.Iic 1))
    (hzero : zeroCheck N W C y wmin = true)
    (hle : ∀ j ≤ W, lane wmin j ≤ lane w j) :
    ∀ t : ℝ, t ≤ 1 → Good (potRow N C y) t (envRow W C w t) 0 := by
  intro t ht
  refine ⟨le_rfl,?_⟩
  intro r hr u hu hy
  rw [add_zero]
  apply (cellDrop hn hcurved hr.1 hu.1 hu.2).trans
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hu.1)
  let i := cell N r
  let j := i+1
  have hi : i < N := cell_lt hn _
  have hj : j ≤ N := hi
  have hpt : (j:ℝ)/N ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),knotUpper hn hj⟩
  have hrt : (lane y j:ℝ)/C ≤ t := by
    rw [← knotValue hn C y hj]
    exact (hanti hr hpt (nextPoint hn hr.2)).trans hy
  have hc' : (0:ℝ)<C := Nat.cast_pos.mpr hc
  have hx : lane y j ≤ C := by
    apply (Nat.cast_le (α := ℝ)).mp
    apply (div_le_one hc').mp
    rw [← knotValue hn C y hj]
    exact (hanti ⟨le_rfl,zero_le_one⟩ hpt hpt.1).trans hz.le
  have hs : C*N*lane y i ≤ C*N*lane y j + envNum W C wmin (lane y j) :=
    Nat.le_of_ble_eq_true (allRows_sound hzero i hi)
  have hh : (C:ℝ)*N*lane y i ≤ C*(N:ℝ)*lane y j + (envNum W C w (lane y j):ℝ) := by
    exact_mod_cast hs.trans (Nat.add_le_add (le_refl _) (envNum_mono hw hc hx hle))
  rw [eval_num hw hc w hx] at hh
  apply le_trans _ (hmono (hrt.trans ht) ht hrt)
  rw [rateEq N C y hi]
  change (N:ℝ)*((lane y i:ℝ)/C - (lane y j:ℝ)/C) ≤ _
  field_simp
  apply le_of_mul_le_mul_left _ hc'
  linarith only [hh]

/-- A common lower row can certify several envelopes at once. -/
theorem zero_sound_of_min (hn : 0 < N) (hw : 0 < W) (hc : 0 < C)
    (hcurved : Curved N C (decode y (N+1)))
    (hanti : AntitoneOn (potRow N C y) (Set.Icc (0:ℝ) 1)) (hz : potRow N C y 0 = 1)
    (hmono : MonotoneOn (envRow W C w) (Set.Iic 1))
    (hzero : zeroCheck N W C y wmin = true)
    (hle : leRows wmin w (W+1) = true) :
    ∀ t : ℝ, t ≤ 1 → Good (potRow N C y) t (envRow W C w t) 0 := by
  exact zero_impl hn hw hc hcurved hanti hz hmono hzero
    (fun j hj => leRows_sound hle j (by omega))

/-- No activation bonus is needed when the rate is evaluated at the full threshold. -/
theorem zero_sound (hn : 0 < N) (hw : 0 < W) (hc : 0 < C)
    (hcurved : Curved N C (decode y (N+1)))
    (hanti : AntitoneOn (potRow N C y) (Set.Icc (0:ℝ) 1)) (hz : potRow N C y 0 = 1)
    (hmono : MonotoneOn (envRow W C w) (Set.Iic 1))
    (hzero : zeroCheck N W C y w = true) :
    ∀ t : ℝ, t ≤ 1 → Good (potRow N C y) t (envRow W C w t) 0 :=
  zero_impl hn hw hc hcurved hanti hz hmono hzero (fun _ _ => le_rfl)

end
end WTAP.Taper
