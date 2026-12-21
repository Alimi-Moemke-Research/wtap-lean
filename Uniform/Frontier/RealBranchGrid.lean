module

public import Uniform.Frontier.RealBranchCert
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Interpolation for the WTAP branch certificate

Lemma 8.1. A joint rounding of the old and new endpoints has only three
possible outcomes. It is convenient to group the two outcomes whose grid
steps have equal length. Then an ordinary two-point concavity inequality
suffices. The two triangles below represent the two possible orders of
the endpoints' fractional parts.
-/

namespace WTAP.Grid

noncomputable section

/-- Node i of the uniform mesh of size 1/N. -/
def point (N i : ℕ) : ℝ := (i : ℝ) / N

/-- At the right endpoint, use the cell on its left. -/
def cell (N : ℕ) (r : ℝ) : ℕ := min ⌊r * N⌋₊ (N - 1)

/-- Weight on the right endpoint of the cell. -/
def weight (N : ℕ) (r : ℝ) : ℝ := r * N - (cell N r : ℝ)

/-- The function on the unit interval interpolating the entries z 0, …, z N. -/
def interpolant (N : ℕ) (z : ℕ → ℝ) (r : ℝ) : ℝ :=
  (1 - weight N r) * z (cell N r) + weight N r * z (cell N r + 1)

/-- Concavity on the nonnegative half-line, stated for two masses. -/
def ConcaveMass (f : ℝ → ℝ) : Prop :=
  ∀ u v α β : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ α → 0 ≤ β → α + β = 1 →
    α * f u + β * f v ≤ f (α * u + β * v)

/-- Properties of the gain used in the extension from mesh points.
The bound expresses monotonicity and the 5a/2 slope bound together. -/
structure ValidGain (Φ : ℝ → ℝ → ℝ) : Prop where
  zero : ∀ D, Φ 0 D = 0
  bound : ∀ a s t δ : ℝ, 0 ≤ a → 0 ≤ δ → s ≤ t + δ →
    Φ a s ≤ Φ a t + 2.5 * a * δ
  concave : ∀ D, ConcaveMass (fun a => Φ a D)

/-- The row-wise form of (18). The minimum over all rows and old masses
can only strengthen this condition. -/
def GridStep (N : ℕ) (z : ℕ → ℝ) (μ Q : ℝ) (P : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) : Prop :=
  ∀ i j : ℕ, i < j → j ≤ N → ∀ q : ℝ, 0 ≤ q → q ≤ point N i → q ≤ Q →
    let a := point N j - point N i
    z i - μ * a - Φ a (z i + μ * (point N i - q)) - min (μ * a) (P q) + 3.5 * a / N ≤ z j

variable {N : ℕ} {z : ℕ → ℝ} {μ Q : ℝ} {P : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}

theorem point_nonneg (N i : ℕ) : 0 ≤ point N i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem point_mono (N : ℕ) : Monotone (point N) := by
  intro i j h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

theorem point_succ (N i : ℕ) : point N (i+1) = point N i + 1 / (N : ℝ) := by
  simp [point, add_div]

theorem cell_lt (hN : 0 < N) (r : ℝ) : cell N r < N :=
  lt_of_le_of_lt (min_le_right _ _) (by omega)

theorem cell_mono (N : ℕ) : Monotone (cell N) := by
  intro r R hr
  exact min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))) le_rfl

theorem weight_nonneg {r : ℝ} (N : ℕ) (hr : 0 ≤ r) : 0 ≤ weight N r := by
  have h : (cell N r : ℝ) ≤ (⌊r * N⌋₊ : ℝ) := Nat.cast_le.mpr (min_le_left _ _)
  exact sub_nonneg.mpr (h.trans (Nat.floor_le (mul_nonneg hr (Nat.cast_nonneg _))))

theorem weight_le_one {r : ℝ} (hN : 0 < N) (hr : r ≤ 1) : weight N r ≤ 1 := by
  unfold weight cell
  rcases le_total ⌊r * N⌋₊ (N - 1) with h | h
  · rw [min_eq_left h]
    linarith only [Nat.lt_floor_add_one (r * (N : ℝ))]
  · rw [min_eq_right h, Nat.cast_sub hN, Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) N)]

theorem coord (hN : 0 < N) (r : ℝ) :
    r = point N (cell N r) + weight N r * (1 / (N : ℝ)) := by
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  unfold point weight
  rw [← mul_div_assoc, mul_one, ← add_div, add_sub_cancel, mul_div_cancel_right₀ _ hn]

theorem interpolant_point (hN : 0 < N) (z : ℕ → ℝ) (i : ℕ) (hi : i ≤ N) :
    interpolant N z (point N i) = z i := by
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have e : point N i * N = (i : ℝ) := div_mul_cancel₀ _ hn
  by_cases h : i < N
  · have c : cell N (point N i) = i := by
      rw [cell, e, Nat.floor_natCast, min_eq_left (show i ≤ N - 1 by omega)]
    simp [interpolant, weight, c, e]
  · obtain rfl : i = N := by omega
    have c : cell i (point i i) = i - 1 := by
      rw [cell, e, Nat.floor_natCast, min_eq_right (Nat.sub_le _ _)]
    have w : weight i (point i i) = 1 := by
      rw [weight, e, c, Nat.cast_sub hN, Nat.cast_one]
      ring
    simp [interpolant, w, c, Nat.sub_add_cancel hN]

@[simp] theorem interpolant_zero (hN : 0 < N) (z : ℕ → ℝ) :
    interpolant N z 0 = z 0 := by
  simpa [point] using interpolant_point hN z 0 (Nat.zero_le _)

@[simp] theorem interpolant_one (hN : 0 < N) (z : ℕ → ℝ) :
    interpolant N z 1 = z N := by
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  simpa [point, div_self hn] using interpolant_point hN z N le_rfl


/-- A fixed real deficit and a fixed bonus. We pin both before taking any averages. -/
def allowance (Φ : ℝ → ℝ → ℝ) (μ D b a : ℝ) : ℝ :=
  μ * a + Φ a D + min (μ * a) b

theorem concave_allowance (hΦ : ValidGain Φ) (μ D b : ℝ) :
    ConcaveMass (allowance Φ μ D b) := by
  intro u v α β hu hv hα hβ hab
  have hc : α * min (μ * u) b + β * min (μ * v) b ≤ min (μ * (α*u + β*v)) b := by
    refine le_min ?_ ?_
    · linarith only [mul_le_mul_of_nonneg_left (min_le_left (μ*u) b) hα,
        mul_le_mul_of_nonneg_left (min_le_left (μ*v) b) hβ]
    · linarith only [mul_le_mul_of_nonneg_left (min_le_right (μ*u) b) hα,
        mul_le_mul_of_nonneg_left (min_le_right (μ*v) b) hβ, congrArg (· * b) hab]
  unfold allowance
  linarith only [hc, hΦ.concave D u v α β hu hv hα hβ hab]

/-- At each rounded pair, the mesh margin pays for replacing the rounded
deficit by the original deficit. In particular we can allow coincident endpoints. -/
private theorem corner
    (hΦ : ValidGain Φ) (hP : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ Q → P s ≤ P t)
    (hp : 0 ≤ P 0) (grid : GridStep N z μ Q P Φ)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N)
    {q D : ℝ} (hq : 0 ≤ q) (hQ : q ≤ Q)
    (hD : z i + μ * (point N i - min q (point N i)) ≤ D + 1.4 / N) :
    z i - z j ≤ allowance Φ μ D (P q) (point N j - point N i) := by
  rcases hij.eq_or_lt with he | h
  · subst j
    have : 0 ≤ P q := hp.trans (hP 0 q le_rfl hq hQ)
    simp [allowance, hΦ.zero, min_eq_left this]
  let a := point N j - point N i
  let q' := min q (point N i)
  have ha : 0 ≤ a := sub_nonneg.mpr (point_mono N hij)
  have hq' : 0 ≤ q' := le_min hq (point_nonneg N i)
  have hq'i : q' ≤ point N i := min_le_right _ _
  have hq'q : q' ≤ q := min_le_left _ _
  have hc : z i - μ * a - Φ a (z i + μ * (point N i - q')) -
              min (μ * a) (P q') + 3.5 * a / N ≤ z j :=
    grid i j h hj q' hq' hq'i (hq'q.trans hQ)
  have hb : min (μ * a) (P q') ≤ min (μ * a) (P q) :=
    min_le_min le_rfl (hP q' q hq' hq'q hQ)
  have hδ : 0 ≤ (1.4 : ℝ) / N := div_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hg := hΦ.bound a (z i + μ * (point N i - q')) D (1.4 / N) ha hδ hD
  have herr : 2.5 * a * (1.4 / (N : ℝ)) = 3.5 * a / N := by ring
  rw [herr] at hg
  change z i - z j ≤ μ * a + Φ a D + min (μ * a) (P q)
  linarith only [hc, hg, hb]

/-- If the left fraction x does not exceed the right fraction y, the rounded
pairs have probabilities (1-y, y-x, x) and lengths (d, d+h, d). -/
private theorem triangle_up {g : ℝ → ℝ} (hg : ConcaveMass g)
    {u v w t d h x y : ℝ} (hd : 0 ≤ d) (hh : 0 ≤ h)
    (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y)
    (h₀ : u - w ≤ g d) (h₁ : v - t ≤ g d) (h₂ : u - t ≤ g (d+h)) :
    (1-x)*u + x*v - ((1-y)*w + y*t) ≤ g (d + (y-x)*h) := by
  have hy' := sub_nonneg.mpr hy
  have hxy' := sub_nonneg.mpr hxy
  have hm := hg d (d+h) (1-y+x) (y-x) hd (add_nonneg hd hh)
    (add_nonneg hy' hx) hxy' (by ring)
  rw [show (1-y+x)*d + (y-x)*(d+h) = d + (y-x)*h by ring] at hm
  linarith only [hm, mul_le_mul_of_nonneg_left h₀ hy', mul_le_mul_of_nonneg_left h₁ hx,
    mul_le_mul_of_nonneg_left h₂ hxy']

/-- In the other triangle the rounded lengths are (d, d-h, d). The closer
pair of endpoints is still ordered. -/
private theorem triangle_down {g : ℝ → ℝ} (hg : ConcaveMass g)
    {u v w t d h x y : ℝ} (hd : 0 ≤ d) (hdh : 0 ≤ d-h)
    (hx : x ≤ 1) (hy : 0 ≤ y) (hyx : y ≤ x)
    (h₀ : u - w ≤ g d) (h₁ : v - t ≤ g d) (h₂ : v - w ≤ g (d-h)) :
    (1-x)*u + x*v - ((1-y)*w + y*t) ≤ g (d + (y-x)*h) := by
  have hx' := sub_nonneg.mpr hx
  have hyx' := sub_nonneg.mpr hyx
  have hm := hg d (d-h) (1-x+y) (x-y) hd hdh (add_nonneg hx' hy) hyx' (by ring)
  rw [show (1-x+y)*d + (x-y)*(d-h) = d + (y-x)*h by ring] at hm
  linarith only [hm, mul_le_mul_of_nonneg_left h₀ hx', mul_le_mul_of_nonneg_left h₁ hy,
    mul_le_mul_of_nonneg_left h₂ hyx']


/-- The two deficit comparisons that are needed at the starting cell.
The left endpoint gains at most the fall of the interpolant, and the
right endpoint gains at most the growth of the linear delay term. -/
private theorem deficit_bounds (hN : 0 < N) (hm : 0 ≤ μ) (hm' : μ ≤ 1.4)
    (drop : ∀ i : ℕ, i < N → 0 ≤ z i - z (i+1) ∧ z i - z (i+1) ≤ 1.4 / N)
    {q r : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r) (hr : r ≤ 1) :
    let i := cell N r
    let D := interpolant N z r + μ * (r-q)
    z i + μ * (point N i - min q (point N i)) ≤ D + 1.4 / N ∧
    z (i+1) + μ * (point N (i+1) - min q (point N (i+1))) ≤ D + 1.4 / N := by
  let i := cell N r
  let x := weight N r
  let h := 1 / (N : ℝ)
  have hx : 0 ≤ x := weight_nonneg N (hq.trans hqr)
  have hx' : x ≤ 1 := weight_le_one hN hr
  have hh : 0 ≤ h := div_nonneg zero_le_one (Nat.cast_nonneg _)
  have he : r = point N i + x * h := coord hN r
  have hl : point N i ≤ r := by linarith only [he, mul_nonneg hx hh]
  have hu : r ≤ point N (i+1) := by
    rw [point_succ]
    change r ≤ point N i + h
    linarith only [he, mul_le_mul_of_nonneg_right hx' hh]
  obtain ⟨hb, ht⟩ := drop i (cell_lt hN r)
  have hz : z (i+1) ≤ interpolant N z r := by
    change z (i+1) ≤ (1-x) * z i + x * z (i+1)
    linarith only [mul_nonneg (sub_nonneg.mpr hx') hb]
  constructor
  · have hs : point N i - min q (point N i) ≤ r - q := by
      rcases le_total q (point N i) with hq' | hq'
      · rw [min_eq_left hq']
        linarith only [hl]
      · rw [min_eq_right hq']
        linarith only [hqr]
    change z i + μ * (point N i - min q (point N i)) ≤
      interpolant N z r + μ * (r - q) + 1.4 / N
    linarith only [ht, hz, mul_le_mul_of_nonneg_left hs hm]
  · have hh' : μ * h ≤ 1.4 / (N : ℝ) := by
      apply le_trans (mul_le_mul_of_nonneg_right hm' hh)
      unfold h
      exact le_of_eq (by ring)
    have ht' : point N (i+1) - q ≤ r - q + h := by
      rw [point_succ]
      change point N i + h - q ≤ r - q + h
      linarith only [hl]
    change z (i+1) + μ * (point N (i+1) - min q (point N (i+1))) ≤
      interpolant N z r + μ * (r - q) + 1.4 / N
    rw [min_eq_left (hqr.trans hu)]
    linarith only [hh', hz, mul_le_mul_of_nonneg_left ht' hm]


/-- Lemma 8.1. Plug in any row of the finite certificate. The interpolant
is the same for all rows, even if they have different domains and gains. -/
theorem step (hN : 0 < N) (hm : 0 ≤ μ) (hm' : μ ≤ 1.4)
    (drop : ∀ i : ℕ, i < N → 0 ≤ z i - z (i+1) ∧ z i - z (i+1) ≤ 1.4 / N)
    (hΦ : ValidGain Φ) (hP : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ Q → P s ≤ P t)
    (hp : 0 ≤ P 0) (grid : GridStep N z μ Q P Φ)
    (r q a : ℝ) (hq : 0 ≤ q) (hqr : q ≤ r) (hQ : q ≤ Q) (ha : 0 ≤ a)
    (hra : r + a ≤ 1) :
    interpolant N z r - μ * a - Φ a (interpolant N z r + μ * (r-q)) - min (μ * a) (P q)
      ≤ interpolant N z (r+a) := by
  let i := cell N r
  let j := cell N (r+a)
  let x := weight N r
  let y := weight N (r+a)
  let h := 1 / (N : ℝ)
  let d := point N j - point N i
  let D := interpolant N z r + μ * (r-q)
  let g := allowance Φ μ D (P q)
  have hg : ConcaveMass g := concave_allowance hΦ _ _ _
  have hrR : r ≤ r+a := le_add_of_nonneg_right ha
  have hr := hq.trans hqr
  have hr' := hrR.trans hra
  have hij : i ≤ j := cell_mono N hrR
  have hj : j < N := cell_lt hN _
  have hx : 0 ≤ x := weight_nonneg N hr
  have hx' : x ≤ 1 := weight_le_one hN hr'
  have hy : 0 ≤ y := weight_nonneg N (hr.trans hrR)
  have hy' : y ≤ 1 := weight_le_one hN hra
  have hh : 0 ≤ h := div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hd : 0 ≤ d := sub_nonneg.mpr (point_mono N hij)
  have had : a = d + (y-x)*h := by
    have e : r = point N i + x*h := coord hN r
    have e' : r+a = point N j + y*h := coord hN (r+a)
    unfold d
    linarith only [e,e']
  obtain ⟨hleft, hright⟩ := deficit_bounds hN hm hm' drop hq hqr hr'
  have h₀ : z i - z j ≤ g d :=
    corner hΦ hP hp grid hij hj.le hq hQ hleft
  have h₁ : z (i+1) - z (j+1) ≤ g d := by
    have eq : d = point N (j+1) - point N (i+1) := by
      rw [point_succ, point_succ]
      unfold d
      ring
    rw [eq]
    exact corner hΦ hP hp grid (Nat.succ_le_succ hij) hj hq hQ hright
  have hres : interpolant N z r - interpolant N z (r+a) ≤ g a := by
    change (1-x)*z i + x*z (i+1) - ((1-y)*z j + y*z (j+1)) ≤ g a
    rw [had]
    rcases le_or_gt x y with hxy | hyx
    · have h₂ : z i - z (j+1) ≤ g (d+h) := by
        have eq : d+h = point N (j+1) - point N i := by
          rw [point_succ]
          unfold d h
          ring
        rw [eq]
        exact corner hΦ hP hp grid (Nat.le_succ_of_le hij) hj hq hQ hleft
      exact triangle_up hg hd hh hx hy' hxy h₀ h₁ h₂
    · have hlt : i+1 ≤ j := by
        by_contra hf
        have e : i = j := by omega
        have eq : d = 0 := by unfold d; rw [e, sub_self]
        have hhp : 0 < h := div_pos zero_lt_one (Nat.cast_pos.mpr hN)
        linarith only [had, eq, ha, mul_neg_of_neg_of_pos (sub_neg.mpr hyx) hhp]
      have eq : d-h = point N j - point N (i+1) := by
        rw [point_succ]
        unfold d h
        ring
      have h₂ : z (i+1) - z j ≤ g (d-h) := by
        rw [eq]
        exact corner hΦ hP hp grid hlt hj.le hq hQ hright
      have hdh : 0 ≤ d-h := by rw [eq]; exact sub_nonneg.mpr (point_mono N hlt)
      exact triangle_down hg hd hdh hx' hy hyx.le h₀ h₁ h₂
  unfold g allowance D at hres
  linarith only [hres]


/-! ## The 32-cell bonus tests of §8.2

An affine extension is determined by its knot values. When the two
fractional parts have sum ≤ 1, use the lower triangle. Otherwise use the
upper triangle. The checks at the right boundary of the domain are
separated, so no value beyond a row's last knot is constrained.
-/

def AffineBonus (p : ℕ → ℝ) (P : ℝ → ℝ) : Prop :=
  ∀ j : ℕ, j < 32 → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    P ((j+s)/32) = (1-s) * p j + s * p (j+1)

/-- The finite tests on a bonus row of length K+1. -/
structure BonusTests (K : ℕ) (p : ℕ → ℝ) : Prop where
  size : K ≤ 32
  zero : p 0 = 0
  nonneg : ∀ i, i ≤ K → 0 ≤ p i
  super : ∀ i j, i+j ≤ K → p i + p j ≤ p (i+j)

variable {K : ℕ} {p : ℕ → ℝ}

theorem AffineBonus.knot (h : AffineBonus p P) (i : ℕ) (hi : i ≤ 32) :
    P ((i : ℝ)/32) = p i := by
  rcases hi.eq_or_lt with he | hlt
  · subst i
    norm_num at *
    simpa using (show P (32/32) = p 32 by
      convert h 31 (by decide) 1 zero_le_one le_rfl using 1 <;> norm_num)
  · simpa using h i hlt 0 le_rfl zero_le_one

private theorem bonus_cell {x u : ℝ} {i : ℕ} (ht : BonusTests K p) (h : AffineBonus p P)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (ex : 32*x = (i:ℝ) + u) (hmax : x ≤ (K:ℝ)/32) :
    P x = (1-u) * p i + u * p (i+1) := by
  have hi : i ≤ K := Nat.cast_le (α := ℝ) |>.mp (by linarith only [hu, ex, hmax])
  have hi' := hi.trans ht.size
  rcases hi'.eq_or_lt with he | hlt
  · have hu0 : u = 0 := by
      have hk : (K:ℝ) ≤ i := Nat.cast_le.mpr (he ▸ ht.size)
      linarith only [ex, hmax, hk, hu]
    rw [show x = (i : ℝ)/32 by linarith only [ex, hu0], h.knot i hi', hu0]
    ring
  · rw [show x = ((i : ℝ)+u)/32 by linarith only [ex], h i hlt u hu hu']

private theorem split_mass {x : ℝ} (hx : 0 ≤ x) :
    ∃ (i : ℕ) (u : ℝ), 0 ≤ u ∧ u ≤ 1 ∧ 32*x = (i:ℝ) + u := by
  let i := ⌊32*x⌋₊
  have hi : (i : ℝ) ≤ 32*x := Nat.floor_le (by linarith only [hx])
  have hi' : 32*x < (i:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨i, 32*x-i, sub_nonneg.mpr hi, by linarith only [hi'], by ring⟩

theorem BonusTests.nonnegative (ht : BonusTests K p) (h : AffineBonus p P)
    (x : ℝ) (hx : 0 ≤ x) (hmax : x ≤ (K:ℝ)/32) : 0 ≤ P x := by
  obtain ⟨i,u,hu,hu',ex⟩ := split_mass hx
  have hi : i ≤ K := Nat.cast_le (α := ℝ) |>.mp (by linarith only [hu, ex, hmax])
  rcases hi.eq_or_lt with he | hlt
  · have eq : x = (i:ℝ)/32 := by rw [← he] at hmax; linarith only [hu, ex, hmax]
    rw [eq, h.knot i (hi.trans ht.size)]
    exact ht.nonneg i hi
  · rw [bonus_cell ht h hu hu' ex hmax]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu') (ht.nonneg i hi))
      (mul_nonneg hu (ht.nonneg (i+1) hlt))


/-- Vertex tests imply superadditivity on the full triangle, including
points for which the sum is exactly the domain endpoint. -/
theorem BonusTests.superadditive (ht : BonusTests K p) (h : AffineBonus p P)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hmax : x+y ≤ (K:ℝ)/32) :
    P x + P y ≤ P (x+y) := by
  obtain ⟨i,u,hu,hu',ex⟩ := split_mass hx
  obtain ⟨j,v,hv,hv',ey⟩ := split_mass hy
  have hn : (↑(i+j) : ℝ) + (u+v) ≤ K := by
    rw [Nat.cast_add]
    linarith only [ex, ey, hmax]
  have hij : i+j ≤ K := Nat.cast_le (α := ℝ) |>.mp (by linarith only [hn, hu, hv])
  rw [bonus_cell ht h hu hu' ex (by linarith only [hmax, hy]),
      bonus_cell ht h hv hv' ey (by linarith only [hmax, hx])]
  rcases hij.eq_or_lt with he | hlt
  · rw [← he] at hn
    have hu0 : u = 0 := by linarith only [hn, hu, hv]
    have hv0 : v = 0 := by linarith only [hn, hu, hv]
    have hs : x+y = (↑(i+j) : ℝ)/32 := by
      rw [Nat.cast_add]
      linarith only [ex, ey, hu0, hv0]
    rw [hs, h.knot (i+j) (hij.trans ht.size), hu0, hv0]
    simpa using ht.super i j hij
  have hi : p (i+1) + p j ≤ p (i+j+1) := by
    rw [show i+j+1 = i+1+j by omega]
    exact ht.super _ _ (by omega)
  have hj : p i + p (j+1) ≤ p (i+j+1) := ht.super _ _ hlt
  rcases le_or_gt (u+v) 1 with hlow | hhigh
  · have es : 32 * (x+y) = (↑(i+j) : ℝ) + (u+v) := by
      rw [Nat.cast_add]
      linarith only [ex, ey]
    rw [bonus_cell ht h (add_nonneg hu hv) hlow es hmax]
    linarith only [mul_le_mul_of_nonneg_left (ht.super i j hij) (sub_nonneg.mpr hlow),
      mul_le_mul_of_nonneg_left hi hu, mul_le_mul_of_nonneg_left hj hv]
  · have hupp : i+j+2 ≤ K := by
      have hlt' : (↑(i+j+1) : ℝ) < K := by
        rw [Nat.cast_succ]
        linarith only [hn, hhigh]
      exact Nat.cast_lt.mp hlt'
    have htop : p (i+1) + p (j+1) ≤ p (i+j+1+1) := by
      rw [show i+j+1+1 = i+1+(j+1) by omega]
      exact ht.super _ _ (by omega)
    have es : 32 * (x+y) = (↑(i+j+1) : ℝ) + (u+v-1) := by
      rw [Nat.cast_succ, Nat.cast_add]
      linarith only [ex, ey]
    have hc := sub_nonneg.mpr hhigh.le
    rw [bonus_cell ht h hc (by linarith only [hu', hv']) es hmax]
    linarith only [mul_le_mul_of_nonneg_left htop hc,
      mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hv'),
      mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hu')]

theorem BonusTests.monotone (ht : BonusTests K p) (h : AffineBonus p P)
    (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ (K:ℝ)/32) :
    P x ≤ P y := by
  have hd := sub_nonneg.mpr hxy
  have hn := ht.nonnegative h (y-x) hd (by linarith only [hx, hy])
  have hs := ht.superadditive h x (y-x) hx hd (by linarith only [hy])
  rw [add_sub_cancel] at hs
  exact le_trans (le_add_of_nonneg_right hn) hs

theorem BonusTests.at_zero (ht : BonusTests K p) (h : AffineBonus p P) :
    P 0 = 0 := by
  simpa [ht.zero] using h.knot 0 (by decide)


/-- The budget on one heavy interval follows from its two endpoint checks.
The light-side coordinate runs through the reflected cell. -/
theorem coupled {A : ℕ} (hA : A < 32)
    {pH pL : ℕ → ℝ} {H L : ℝ → ℝ} {k : ℝ}
    (hH : AffineBonus pH H) (hL : AffineBonus pL L)
    (lo : pH A + pL (32-A) ≤ k) (hi : pH (A+1) + pL (31-A) ≤ k)
    (t : ℝ) (ht : (A:ℝ)/32 ≤ t) (ht' : t ≤ ((A:ℝ)+1)/32) :
    H t + L (1-t) ≤ k := by
  let s := 32*t - (A : ℝ)
  have hs : 0 ≤ s := by unfold s; linarith only [ht]
  have hs' : s ≤ 1 := by unfold s; linarith only [ht']
  have hu := sub_nonneg.mpr hs'
  have eH := hH A hA s hs hs'
  have eL := hL (31-A) (by omega) (1-s) hu (by linarith only [hs])
  rw [show ((A:ℝ)+s)/32 = t by unfold s; ring] at eH
  rw [show ((↑(31-A) : ℝ)+(1-s))/32 = 1-t by
        rw [Nat.cast_sub (show A ≤ 31 by omega)]
        norm_num
        unfold s
        ring,
      show 31-A+1 = 32-A by omega] at eL
  rw [eH, eL]
  linarith only [mul_le_mul_of_nonneg_left lo hu, mul_le_mul_of_nonneg_left hi hs]

end
end WTAP.Grid

namespace WTAP.Grid

open WTAP.Cert

noncomputable section

/-- The numerical checks shared by all rows, with z in units of one. -/
structure PotentialTests (μ k : ℝ) (z : ℕ → ℝ) (L : ℕ → ℕ → ℝ) : Prop where
  start : z 0 = 1
  finish : z 16384 ≤ -k
  slope : ∀ i : ℕ, i < 16384 → 0 ≤ z i - z (i+1) ∧ z i - z (i+1) ≤ 1.4 / 16384
  chords : ChordTests μ z L

variable {μ k Q : ℝ} {K : ℕ} {w p z : ℕ → ℝ} {L : ℕ → ℕ → ℝ}

theorem valid_gain (hw : ∀ j < 24, 0 ≤ w j ∧ w j ≤ 2.5) : ValidGain (gain w) where
  zero := gain_zero w
  bound := gain_bound w hw
  concave := fun D u v α β _ _ => gain_concave w D u v α β

/-- The candidate comparisons in q and the coarse chord checks are enough
to supply every positive grid-step inequality used above. -/
theorem grid_of_tests (hm : 0 < μ) (hc : ChordTests μ z L) (hk : KnotTests w p μ Q z L) :
    GridStep 16384 z μ Q (bonus p) (gain w) := by
  intro i j hij hj q hq hqi hqQ
  have hn : ∀ t, point 16384 t = node t := by intro t; norm_num [point, node]
  rw [hn] at hqi
  simpa only [hn, Nat.cast_ofNat] using grid_step w p μ Q z L hm hc hk i j hij hj q hq hqi hqQ

/-- A single simultaneous potential for every profile. -/
def Z (z : ℕ → ℝ) := interpolant 16384 z

theorem PotentialTests.endpoints (hz : PotentialTests μ k z L) :
    Z z 0 = 1 ∧ Z z 1 ≤ -k := by
  unfold Z
  rw [interpolant_zero (by decide), interpolant_one (by decide)]
  exact ⟨hz.start, hz.finish⟩

/-- The entire chain from the finite checks (16), (19), (20) to (15).
The extent K of the tabulated bonus can exceed the allowed old mass Q. -/
theorem step_of_tests (hm : 0 < μ) (hm' : μ ≤ 1.4)
    (hz : PotentialTests μ k z L) (hw : ∀ j < 24, 0 ≤ w j ∧ w j ≤ 2.5)
    (hp : BonusTests K p) (hdom : Q ≤ (K:ℝ)/32) (hk : KnotTests w p μ Q z L)
    (r q a : ℝ) (hq : 0 ≤ q) (hqr : q ≤ r) (hQ : q ≤ Q) (ha : 0 ≤ a)
    (hra : r + a ≤ 1) :
    Z z r - μ * a - gain w a (Z z r + μ * (r-q)) - min (μ * a) (bonus p q)
      ≤ Z z (r+a) := by
  apply step (by decide : 0 < 16384) hm.le hm' _ (valid_gain hw) _ _
    (grid_of_tests hm hz.chords hk) r q a hq hqr hQ ha hra
  · simpa only [Nat.cast_ofNat] using hz.slope
  · exact fun s t hs hst ht => hp.monotone (bonus_on_cell p) s t hs hst (ht.trans hdom)
  · exact (hp.at_zero (bonus_on_cell p)).ge


#print axioms BonusTests.superadditive
#print axioms coupled
#print axioms step_of_tests

end
end WTAP.Grid
