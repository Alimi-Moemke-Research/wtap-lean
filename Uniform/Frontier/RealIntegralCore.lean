module

public import Uniform.Frontier.SeparatorSigned

@[expose] public section


/-! Signed degree feasibility and rigid points, adapted from WTAP.Rooted. -/
noncomputable section
namespace WTAP.Local.Signed

open Finset
open scoped Classical

variable {V K : Type} [Fintype K]

def eval (A : K → V → ℤ) (x : K → ℝ) (v : V) : ℝ :=
  ∑ l, (A l v : ℝ) * x l

def boundary (A : K → V → ℤ) (x : K → ℝ) (S : Finset V) : ℝ :=
  ∑ l, if Odd (∑ v ∈ S, A l v) then x l else 0

/-- All signed degree constraints, with slacks included among the variables. -/
structure Feasible (H : Finset V) (A : K → V → ℤ) (b : V → ℤ) (x : K → ℝ) : Prop where
  nonneg : ∀ l, 0 ≤ x l
  eq : ∀ v ∈ H, eval A x v = (b v : ℝ)
  odd : ∀ S ⊆ H, Odd (∑ v ∈ S, b v) → 1 ≤ boundary A x S

def Solution (H : Finset V) (A : K → V → ℤ) (b : V → ℤ) (x : K → ℝ) : Prop :=
  ∃ D : Law (K → ℕ), (∀ i v, v ∈ H → eval A (fun l => D.out i l) v = (b v : ℝ)) ∧
    ∀ l, D.avg (fun z => (z l : ℝ)) ≤ x l

/-- Abstract signed b-matching decomposition. Weak marginal domination avoids any
    boundedness assumption on the polyhedron. -/
def DegreeTheorem (V K : Type) [Fintype K] : Prop :=
  ∀ H : Finset V, ∀ A : K → V → ℤ, ∀ b : V → ℤ, ∀ x : K → ℝ,
    Sparse H A → Feasible H A b x → Solution H A b x

def Tight (H : Finset V) (A : K → V → ℤ) (b : V → ℤ) (x : K → ℝ) (S : Finset V) : Prop :=
  S ⊆ H ∧ Odd (∑ v ∈ S, b v) ∧ boundary A x S = 1

def Splittable (H : Finset V) (A : K → V → ℤ) (b : V → ℤ) (x : K → ℝ) : Prop :=
  ∃ S : Finset V, Tight H A b x S ∧ 2 ≤ S.card ∧ S.card < H.card

def Rigid (H : Finset V) (A : K → V → ℤ) (b : V → ℤ) (x : K → ℝ) : Prop :=
  ∀ d : K → ℝ, (∀ l, x l = 0 → d l = 0) →
    (∀ v ∈ H, eval A d v = 0) →
    (∀ S, Tight H A b x S → boundary A d S = 0) → ∀ l, d l = 0

def crossingLabels (A : K → V → ℤ) (S : Finset V) : Finset K :=
  univ.filter (fun l => Odd (∑ v ∈ S, A l v))

def inside (A : K → V → ℤ) (S : Finset V) (l : K) : Prop := ∃ v ∈ S, A l v ≠ 0

end WTAP.Local.Signed
end
