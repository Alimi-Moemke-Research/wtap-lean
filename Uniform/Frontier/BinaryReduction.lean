module

public import Uniform.Frontier.BinaryComb
public import Uniform.Frontier.BinaryProjection

@[expose] public section


/-!
A marginal rounding theorem for rooted binary trees suffices for
all rooted trees. The expanded instance has n + |E| vertices, 2|E|
edges and |L| + |E| links. Auxiliary links receive value one. Their
costs can be set to zero.
-/
noncomputable section
namespace WTAP.BinaryExpansion

open Finset Price Rooted
open scoped Classical

variable {n : ℕ} {E L : Type} [Fintype E] (D : Tree (Fin n) E)

omit [Fintype E] in
/-- The path between the endpoints of a tree edge contains just that edge. -/
private theorem adjacent (i e : E) :
    Xor (Below D (D.dst e) (D.src i)) (Below D (D.dst e) (D.dst i)) ↔ e = i := by
  by_cases h : e = i
  · subst i
    have hn : ¬ Below D (D.dst e) (D.src e) := fun hs => (D.down e).not_ge hs.le
    simp [Xor, hn, Below.self]
  · have hh : Below D (D.dst e) (D.dst i) ↔ Below D (D.dst e) (D.src i) :=
      ⟨fun h' => h'.up (fun he => h (D.single he.symm)) rfl, Below.down i⟩
    simp [Xor, hh, h]

/-- Retain all original endpoints. Give every chain edge its own
parallel auxiliary link. -/
def endpoints (ends : L → Bool → Fin n) : L ⊕ E → Bool → Fin (Size n E) :=
  Sum.elim (fun l j => top D (ends l j)) (fun e j =>
    if j then (comb D).dst (.inr e) else (comb D).src (.inr e))

theorem incidence (ends : L → Bool → Fin n) :
    Extension (cutPath D ends) (cutPath (comb D) (endpoints D ends)) := by
  constructor
  · intro l e
    simp only [cutPath, mem_filter, mem_univ, true_and]
    change Xor (Below (comb D) (top D (D.dst e)) (top D (ends l false)))
      (Below (comb D) (top D (D.dst e)) (top D (ends l true))) ↔ _
    rw [top_iff, top_iff]
  · intro a
    ext e
    simp only [cutPath, mem_filter, mem_univ, true_and, mem_singleton]
    exact adjacent (comb D) (.inr a) e

/-- The only hypothesis is the binary-tree rounding theorem,
including unary vertices and the case of a one-vertex tree. -/
def BinaryRounding (ρ : ℝ) : Prop :=
  ∀ {m : ℕ} {F C : Type} [Fintype F] [Fintype C]
      (T : Tree (Fin m) F) {r : Fin m}, (∀ v, Below T r v) →
      (∀ v, (univ.filter fun e => T.src e = v).card ≤ 2) →
      ∀ (tips : C → Bool → Fin m) (z : C → ℝ),
        Cut (cutPath T tips) z → Rounded ρ (cutPath T tips) z

variable [Fintype L]

/-- All scheduling and rounding take place after expansion. -/
theorem reduce {ρ : ℝ} (hb : BinaryRounding ρ)
    {r : Fin n} (hr : ∀ v, Below D r v)
    (ends : L → Bool → Fin n) (x : L → ℝ) (hx : Cut (cutPath D ends) x) :
    Rounded ρ (cutPath D ends) x := by
  have he := incidence D ends
  exact he.project (hb (comb D) (rooted D hr) (binary D)
    (endpoints D ends) (extend x) (he.feasible hx))

end WTAP.BinaryExpansion
end

#print axioms WTAP.BinaryExpansion.incidence
#print axioms WTAP.BinaryExpansion.reduce
