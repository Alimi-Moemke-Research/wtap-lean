module

public import Uniform.Frontier.NumericSpec
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum

@[expose] public section


/-!
Real interpretation of the branch tables in NumericSpec. The bonus,
profiles and strong-mode constants have the same normalizations as in
the v2 certificate and the real feasibility proof.
-/
namespace WTAP.Cert
open Finset
noncomputable section

/-- Part of a bin of width δ before position x from the bin's start. -/
def clip (δ x : ℝ) : ℝ := min δ (max 0 x)

/-- Piecewise linear bonus, from function values in units of one. -/
def bonus (p : ℕ → ℝ) (q : ℝ) : ℝ :=
  p 0 + ∑ j ∈ range 32, (p (j+1) - p j) * clip 1 (32*q - j)

/-- Simultaneous coverage at a single apex. -/
def response (x : ℝ) : ℝ := min x (min (1/3 + x/2) 1)

/-- The integral in (13) for a profile w with 24 equal bins. -/
def gain (w : ℕ → ℝ) (a D : ℝ) : ℝ :=
  ∑ j ∈ range 24, clip (1/24) (D - j/24) * response (a * w j)

/-- The grid points that enter equations (16) to (20). -/
def node (i : ℕ) : ℝ := (i : ℝ) / 16384

def coarse (h : ℕ) : ℝ := (h : ℝ) / 256

end
end WTAP.Cert

noncomputable section
namespace WTAP.Strong

def μ : ℝ := 0.547358
def g : ℝ := 0.771944
def k : ℝ := 0.048711

theorem factor : g + 2*μ = 93333 / 50000 := by norm_num [g,μ]
theorem strict : (93333:ℝ) / 50000 < 28 / 15 := by norm_num
theorem decimal : (93333:ℝ) / 50000 = 1.866660 := by norm_num

#print axioms factor
#print axioms strict
end WTAP.Strong
end

namespace WTAP.Branch

open Finset

def profile : Row → List ℕ
  | .base => reflectHalf wBase
  | .heavy b => (fork b).wH
  | .light b => (fork b).wH.reverse
  | .same b => reflectHalf (fork b).wLL

/-- K bounds the argument used for superadditivity, cap bounds q.
For the symmetric row, superadditivity must hold out to one. -/
def K : Row → ℕ
  | .base => 32
  | .heavy b => A b + 1
  | .light b => 32 - A b
  | .same b => 32 - A b

def cap : Row → ℕ
  | .base => 16
  | .heavy b => A b + 1
  | .light b => 32 - A b
  | .same b => 32 - A b

def opposite : Row → Row
  | .base => .base
  | .heavy b => .light b
  | .light b => .heavy b
  | .same b => .same b

def rawW (t : Row) : ℕ → ℕ := entry (profile t)

theorem A_bounds (b : Fin 16) : 16 ≤ A b ∧ A b < 32 := by unfold A; omega

theorem limits (t : Row) : cap t ≤ K t ∧ K t ≤ 32 := by
  cases t <;> simp [cap, K, A]
  omega

noncomputable section

def p (t : Row) (j : ℕ) : ℝ := (rawP t j : ℝ) / 1000000
def w (t : Row) (j : ℕ) : ℝ := (rawW t j : ℝ) / 100000
def Q (t : Row) : ℝ := (cap t : ℝ) / 32

/-- The value of the bonus at an actual incoming mass. -/
def P (t : Row) : ℝ → ℝ := Cert.bonus (p t)

/-- Only the light side needs two profiles. The Boolean specifies
whether the opposite arm is light, including the empty arm. -/
def variant : Row → Bool → Row
  | .light b, true => .same b
  | t, _ => t

def isLight : Row → Bool
  | .heavy _ => false
  | _ => true

@[simp] theorem variant_p (t : Row) (b : Bool) : p (variant t b) = p t := by
  cases t <;> cases b <;> rfl

@[simp] theorem variant_Q (t : Row) (b : Bool) : Q (variant t b) = Q t := by
  cases t <;> cases b <;> rfl

/-- Validity for an entire set of branches. The assignment works for
all links at once. Zero branches and one branch are allowed. -/
structure Chosen {ι : Type*} [Fintype ι] (m : ι → ℝ) (t : ι → Row) : Prop where
  valid : ∀ i, m i ≤ Q (t i)
  budget : (∑ i, P (t i) (m i)) ≤ 0.048711
  pairs : ∀ i j, i ≠ j →
    opposite (variant (t i) (isLight (t j))) = variant (t j) (isLight (t i))

end
end WTAP.Branch
