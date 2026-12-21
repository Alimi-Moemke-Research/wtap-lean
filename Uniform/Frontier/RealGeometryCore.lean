module

public import Uniform.Frontier.RealArmsCore
public import Uniform.Frontier.RealTrim

@[expose] public section


/-!
Semantic pieces, saved arm suffixes and the four repair options.
Definitions from WTAP.Geometry, WTAP.Repair, WTAP.Execute and WTAP.Options.
-/
noncomputable section
namespace WTAP

variable {E L : Type}

def Nested (path : L → Finset E) (allowed : Finset L) (seg : Finset E) : Prop :=
  ∀ e ∈ seg, ∀ f ∈ seg,
    (∀ i ∈ allowed, e ∈ path i → f ∈ path i) ∨ (∀ i ∈ allowed, f ∈ path i → e ∈ path i)

end WTAP

namespace WTAP.Exec
open Finset Price
open scoped Classical
variable {n : ℕ} {E L : Type} [Fintype L] [Fintype E] {D : Tree (Fin n) E}
    {A : Arms D L} {path : L → Finset E}

def allowed (birth : L → Fin n) (i : ℕ) :=
  univ.filter (fun l => (birth l).val < i)

def sharedCost (birth : L → Fin n) (x : L → ℝ) (g : ℝ) (i : ℕ) (l : L) :=
  if (birth l).val = i then g * x l else 0

/-- A geometric description of the four repair options. -/
structure Options (A : Arms D L) (path : L → Finset E) where
  atTime : L → Choice → Fin n
  seg : L → Choice → Finset E
  timing : ∀ l c, A.birth l ≤ atTime l c
  sub : ∀ l c, seg l c ⊆ path l
  chain : ∀ l c, Nested path (allowed A.birth ((atTime l c).val+1)) (seg l c)
  eqn : ∀ l c e v, A.M l c e v = if atTime l c = v ∧ e ∈ seg l c then 1 else 0

end WTAP.Exec

open Finset
open scoped Classical

namespace WTAP.Geometry

open Price

variable {n : ℕ} {E L : Type} [Fintype E] [Fintype L]
    {D : Tree (Fin n) E} (A : Arms D L)
    {k : L → ℕ} {x : L → ℝ}

abbrev Piece (k : L → ℕ) (x : L → ℝ) := Trim.Portion (path A) k x

def saved (p : Piece A k x) (j : Bool) : Finset E :=
  univ.filter fun e => A.w p.1 j e ≠ 0 ∧ Trim.retained e p

/-- Activation is the first surviving source on the arm. For the empty
suffix, the nominal activation time is birth and all its loads are zero. -/
def activation (p : Piece A k x) (j : Bool) : Fin n :=
  if hn : (saved A p j).Nonempty then
    ((saved A p j).image D.src).min' (hn.image D.src)
  else A.birth p.1

def arms (k : L → ℕ) (x : L → ℝ) : Arms D (Piece A k x) where
  birth p := A.birth p.1
  tip p := A.tip p.1
  w p := A.w p.1
  active p j e t :=
    if Trim.retained e p then (if activation A p j = t then A.w p.1 j e else 0) else 0
  path p := A.path p.1
  separate p := A.separate p.1
  nonneg := by
    intro p j e v
    split_ifs <;> first | exact A.w_nonneg _ _ _ | exact le_rfl
  contained := by
    intro p j e
    by_cases h : Trim.retained e p
    · simp [h]
    · simp [h, A.w_nonneg]

/-- For an edge on a portion, the side is unique. -/
def time (e : E) (p : Piece A k x) : Fin n :=
  if A.w p.1 false e ≠ 0 then activation A p false else activation A p true

def fullArm (l : L) (j : Bool) : Finset E := univ.filter (fun e => A.w l j e ≠ 0)

def seg (p : Piece A k x) (c : Choice) :=
  if c.1 then saved A p c.2 else fullArm A p.1 c.2

def stage (p : Piece A k x) (c : Choice) :=
  if c.1 then activation A p c.2 else A.birth p.1

#print axioms arms
#print axioms stage
end WTAP.Geometry
end
