module
public import Quintic

/-! # Quartic potential and supporting lines

A source cell and its tangent locations are specified by two affine
functions on the unit interval. Their endpoints are in millionths.
For a source r, replace Y(u) by the supporting line at the associated
tangent location t. The resulting lower bound on the slack is affine
in the target u. It suffices to check this lower bound at r and at 1.
Both endpoint expressions have degree at most five in the cell parameter. -/
@[expose] public section
noncomputable section
namespace WTAP.Quartic
set_option maxHeartbeats 1500000

def Y (r : ℝ) : ℝ := 1 + r * (-0.7699 + r * (0.5982 + r * (-0.5284 + r * 0.2123)))

/-- The negative derivative of Y. -/
def D (r : ℝ) : ℝ := 0.7699 + r * (-1.1964 + r * (1.5852 + r * (-0.8492)))

def Z (r : ℝ) : ℝ := Y r - 0.55475*r

theorem tangent (r u : ℝ) : Y r - (u-r) * D r ≤ Y u := by
  have h : 0 ≤ 0.5982 - 0.5284*(2*r+u) + 0.2123*(3*r^2+2*r*u+u^2) := by
    linarith only [sq_nonneg (8492*r-5284),sq_nonneg (4246*(u+r)-5284)]
  unfold Y D
  linarith only [mul_nonneg (sq_nonneg (u-r)) h]

theorem D_anti : Antitone D := by
  intro r u h
  rcases h.eq_or_lt with he|hl
  · rw [he]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
  linarith only [tangent r u,tangent u r]

theorem Y_anti {r u : ℝ} (h : r ≤ u) (hu : u ≤ 1) : Y u ≤ Y r := by
  have hd : 0 ≤ D u := (by norm_num [D] : 0 ≤ D 1).trans (D_anti hu)
  linarith only [tangent u r,mul_nonneg (sub_nonneg.mpr h) hd]

theorem Z_anti {r u : ℝ} (h : r ≤ u) (hu : u ≤ 1) : Z u ≤ Z r := by
  unfold Z
  linarith only [h,Y_anti h hu]

/-- A line with slope m / 10⁶ and constant term p / 10⁶. -/
structure Line where
  m : ℤ
  p : ℤ
  deriving DecidableEq

def Line.eval (l : Line) (t : ℝ) := ((l.m:ℝ)*t+l.p) / 1000000

def Line.dual (l : Line) : Line := ⟨l.m,770500-l.m-l.p⟩

theorem Line.dual_eq (l : Line) (t : ℝ) : l.dual.eval t = 0.7705 - l.eval (1-t) := by
  unfold dual eval
  dsimp only
  push_cast
  ring

/-- An affine map specified by its two endpoint values in millionths. -/
structure Ramp where
  l : ℤ
  h : ℤ

def Ramp.eval (I : Ramp) (x : ℝ) := (I.l:ℝ)/1000000 + ((I.h:ℝ)-I.l)/1000000*x
def Ramp.sample (I : Ramp) (i : ℤ) := 5*I.l+(I.h-I.l)*i

theorem Ramp.linear (I : Ramp) (n : ℕ) : Shape (n+1) I.eval :=
  Shape.line _ _ _

theorem Ramp.covers (I : Ramp) {r : ℝ} (hl : (I.l:ℝ)/1000000 ≤ r)
    (hu : r ≤ (I.h:ℝ)/1000000) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, I.eval x = r := by
  have hc : Continuous I.eval := continuous_const.add (continuous_const.mul continuous_id)
  apply intermediate_value_Icc zero_le_one hc.continuousOn
  constructor <;> unfold Ramp.eval <;> linarith

theorem Y_shape (I : Ramp) : Shape 4 (fun x => Y (I.eval x)) := by
  have a := (Shape.const 0 0.2123).mul (I.linear 0)
  have b := ((Shape.const 1 (-0.5284)).add a).mul (I.linear 0)
  have c := ((Shape.const 2 0.5982).add b).mul (I.linear 0)
  have d := ((Shape.const 3 (-0.7699)).add c).mul (I.linear 0)
  exact (Shape.const 4 1).add d

theorem D_shape (I : Ramp) : Shape 4 (fun x => D (I.eval x)) := by
  have a := (Shape.const 1 (-0.8492)).mul (I.linear 0)
  have b := ((Shape.const 2 1.5852).add a).mul (I.linear 0)
  have c := ((Shape.const 3 (-1.1964)).add b).mul (I.linear 0)
  exact (Shape.const 4 0.7699).add c

theorem Line.shape (L : Line) {f : ℝ → ℝ} (h : Shape 4 f) :
    Shape 4 (fun x => L.eval (f x)) := by
  simp only [Line.eval,div_eq_inv_mul]
  exact ((h.scale L.m).add (Shape.const 4 L.p)).scale _

/-- Lower bound on the slack in the equal-mass test using the tangent
at t and the line L in the envelope. -/
def tangentGap (L : Line) (r t u : ℝ) :=
  Y t - Y r + 0.04255*r - (u-t)*D t + (u-r)*L.eval (Z r)

theorem gap_shape (L : Line) (I T U : Ramp) :
    Shape 5 (fun x => tangentGap L (I.eval x) (T.eval x) (U.eval x)) := by
  have a := ((Y_shape T).sub (Y_shape I)).add ((I.linear 3).scale 0.04255)
  have b := (D_shape T).mul ((U.linear 0).sub (T.linear 0))
  have c := (L.shape ((Y_shape I).sub ((I.linear 3).scale 0.55475))).mul
    ((U.linear 0).sub (I.linear 0))
  simpa only [one_mul,tangentGap,Z] using (((a.mul (Shape.const 1 1)).sub b).add c)

theorem d_shape (L : Line) (I : Ramp) :
    Shape 5 (fun x => L.eval (Y (I.eval x)) - D (I.eval x)) := by
  simpa only [one_mul] using
    (((L.shape (Y_shape I)).sub (D_shape I)).mul (Shape.const 1 1))

/- The following integer formulas use B = 5000000 and C = 1000000.
The potential has scale CB^4, its negative derivative CB^3. -/
def B : ℤ := 5000000
def C : ℤ := 1000000
def Ynum (r : ℤ) : ℤ :=
  C*B^4 + r*(-769900*B^3 + r*(598200*B^2 + r*(-528400*B + r*212300)))
def Dnum (r : ℤ) : ℤ :=
  769900*B^3+r*(-1196400*B^2+r*(1585200*B-r*849200))
def Znum (r : ℤ) : ℤ := Ynum r - 554750*r*B^3
def Line.num (L : Line) (t : ℤ) : ℤ := L.m*t+L.p*C*B^4

def dSample (L : Line) (I : Ramp) (i : ℤ) : ℤ :=
  let r := I.sample i
  L.num (Ynum r) - Dnum r * C * B

def gSample (L : Line) (I T U : Ramp) (i : ℤ) : ℤ :=
  let r := I.sample i
  let t := T.sample i
  let u := U.sample i
  (Ynum t - Ynum r + 42550*r*B^3 - (u-t)*Dnum t)*C*B + (u-r)*L.num (Znum r)

private theorem y_eval (I : Ramp) (i : ℤ) :
    (Ynum (I.sample i) : ℝ) = 1000000*5000000^4 * Y (I.eval (i/5)) := by
  unfold Ynum Ramp.sample C B Y Ramp.eval
  push_cast
  ring

private theorem d_eval (I : Ramp) (i : ℤ) :
    (Dnum (I.sample i) : ℝ) = 1000000*5000000^3 * D (I.eval (i/5)) := by
  unfold Dnum Ramp.sample B D Ramp.eval
  push_cast
  ring

private theorem s_eval (I : Ramp) (i : ℤ) :
    (I.sample i:ℝ) = 5000000 * I.eval (i/5) := by
  unfold Ramp.sample Ramp.eval
  push_cast
  ring

theorem d_sound (L : Line) (I : Ramp) (h : test (dSample L I) = true)
    (r : ℝ) (hl : (I.l:ℝ)/1000000 ≤ r) (hu : r ≤ (I.h:ℝ)/1000000) :
    D r ≤ L.eval (Y r) := by
  obtain ⟨x,hx,rfl⟩ := I.covers hl hu
  refine sub_nonneg.mp (sound (S := 1000000^2*5000000^4) (d_shape L I)
    (by norm_num) ?_ h x hx)
  intro i
  simp only [dSample,Line.num,C,B,Line.eval]
  push_cast
  rw [y_eval,d_eval]
  ring

theorem g_sound (L : Line) (I T U : Ramp) (h : test (gSample L I T U) = true)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ tangentGap L (I.eval x) (T.eval x) (U.eval x) := by
  refine sound (S := 1000000^2*5000000^5) (gap_shape L I T U) (by norm_num) ?_ h x hx
  intro i
  simp only [gSample,Line.num,C,B,Znum,tangentGap,Z,Line.eval]
  push_cast
  rw [y_eval,y_eval,d_eval,s_eval,s_eval,s_eval]
  ring

def oneRamp : Ramp := ⟨1000000,1000000⟩

def good (L : Line) (I T : Ramp) :=
  test (gSample L I T I) && test (gSample L I T oneRamp)

/-- The two endpoint checks cover every target in the allowed range. -/
theorem good_sound (L : Line) (I T : Ramp) (h : good L I T = true)
    (r u : ℝ) (hl : (I.l:ℝ)/1000000 ≤ r) (hu : r ≤ (I.h:ℝ)/1000000)
    (hru : r ≤ u) (hu1 : u ≤ 1) :
    Y r - Y u ≤ (u-r)*L.eval (Z r) + 0.04255*r := by
  obtain ⟨x,hx,rfl⟩ := I.covers hl hu
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
  have a := g_sound L I T I h0 x hx
  have b := g_sound L I T oneRamp h1 x hx
  rw [show oneRamp.eval x = 1 by norm_num [oneRamp,Ramp.eval]] at b
  unfold tangentGap at a b
  have c := tangent (T.eval x) u
  rcases le_total (D (T.eval x)) (L.eval (Z (I.eval x))) with hle|hge
  · linarith only [a,c,mul_nonneg (sub_nonneg.mpr hru) (sub_nonneg.mpr hle)]
  · linarith only [b,c,mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hge)]
end WTAP.Quartic
end
