module

public import Uniform.Frontier.RealBranchCore
public import Uniform.Frontier.RealArmsCore
public import Uniform.Frontier.RealTrimBase

@[expose] public section


/-!
Admissible branch rows and the default profile, from WTAP.Schedules.
-/
open Finset
noncomputable section
namespace WTAP.Price
variable {n : ℕ} {E : Type*} [Fintype E]

/-- A row constant in a branch and chosen on each outgoing edge.
The harmless default row on incomparable edges can be heavy 15, with Q=1. -/
structure Rows (D : Tree (Fin n) E) (c : E → Counts n) (t : E → ℕ → Branch.Row) : Prop where
  domain : ∀ e (v : Fin n), (c e).q v.val ≤ Branch.Q (t e v.val)
  branch : ∀ (v : Fin n) i e, D.src e = D.dst i → D.dst i ≠ v → t e v.val = t i v.val
  budget : ∀ v : Fin n,
    flow D.src (fun e => Branch.P (t e v.val) ((c e).q v.val)) v ≤ 0.048711

/-- Only used when v is not above the edge. Then no link born at v
has an arm containing that edge, while the old mass on the common
clock may be as large as one. -/
def filler : Branch.Row := .heavy 15

theorem filler_Q : Branch.Q filler = 1 := by
  norm_num [Branch.Q, Branch.cap, Branch.A, filler]

open Branch

/-- Compatibility at a fork, restricted to pairs of distinct outgoing edges. -/
def Compatible (D : Tree (Fin n) E) (t : E → ℕ → Row) :=
  ∀ (v : Fin n) e f, D.src e = v → D.src f = v → e ≠ f →
    opposite (variant (t e v.val) (isLight (t f v.val))) =
      variant (t f v.val) (isLight (t e v.val))

end WTAP.Price
end
