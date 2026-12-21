module

public import Uniform.Frontier.RootSpec
public import Mathlib.Data.Fintype.Sum

@[expose] public section


/-!
A binary rooted tree with one new vertex for each original edge.

Each old vertex heads a chain of attachment vertices, one for each
child. Each attachment has the old edge to the child and at most
one edge continuing the chain. Contracting the chains restores
the original rooted tree, including its original edge labels.
-/

noncomputable section
namespace WTAP.BinaryExpansion
open Finset Price
open scoped Classical

variable {n : ℕ} {E : Type} [Fintype E] (D : Tree (Fin n) E)

abbrev Node (n : ℕ) (E : Type) := Fin n ⊕ E

/-- The vertex to which an attachment is contracted. -/
def base : Node n E → Fin n := Sum.elim id D.src

/-- Keep each original vertex immediately before its attachments. -/
def level : Node n E → ℕ :=
  Sum.elim (fun v => 2 * v.val) (fun e => 2 * (D.src e).val + 1)

abbrev Size (n : ℕ) (E : Type) [Fintype E] := Fintype.card (Node n E)

theorem size : Size n E = n + Fintype.card E := by
  simp [Size, Node]

def code : Node n E ≃ Fin (Size n E) :=
  let π := Fintype.equivFin (Node n E)
  (π.trans (Equiv.ofBijective (Time.Root.code (level D ∘ π.symm))
    (Time.Root.bijective _))).trans (finCongr (Fintype.card_fin _))

private theorem code_lt {v w : Node n E} (h : level D v < level D w) :
    code D v < code D w := by
  let π := Fintype.equivFin (Node n E)
  apply Time.Root.number_mono (d := level D ∘ π.symm) (u := π v) (v := π w)
  exact Or.inl (by simpa using h)

def top (v : Fin n) : Fin (Size n E) := code D (.inl v)

theorem top_lt (e : E) : top D (D.src e) < code D (.inr e) :=
  code_lt D (Nat.lt_succ_self _)

def earlier (e : E) := univ.filter (fun v =>
  base D v = D.src e ∧ code D v < code D (.inr e))

theorem predecessor (e : E) :
    ∃ v, v ∈ earlier D e ∧ ∀ w ∈ earlier D e, code D w ≤ code D v :=
  exists_max_image _ _ ⟨.inl (D.src e), mem_filter.mpr ⟨mem_univ _,rfl,top_lt D e⟩⟩

/-- The previous vertex on the chain of the parent of edge e. -/
def prev (e : E) := (predecessor D e).choose

theorem prev_base (e : E) : base D (prev D e) = D.src e :=
  (mem_filter.mp (predecessor D e).choose_spec.1).2.1

theorem prev_lt (e : E) : code D (prev D e) < code D (.inr e) :=
  (mem_filter.mp (predecessor D e).choose_spec.1).2.2

private theorem next_unique {e f : E} (h : prev D e = prev D f) :
    code D (.inr e) ≤ code D (.inr f) := by
  by_contra! hlt
  have he : base D (.inr f) = D.src e :=
    (prev_base D f).symm.trans ((congrArg (base D) h.symm).trans (prev_base D e))
  have hs : code D (.inr f) ≤ code D (prev D e) :=
    (predecessor D e).choose_spec.2 _ (mem_filter.mpr ⟨mem_univ _, he, hlt⟩)
  rw [h] at hs
  exact (prev_lt D f).not_ge hs

theorem prev_injective : Function.Injective (prev D) := by
  intro e f hef
  exact Sum.inr.inj ((code D).injective (le_antisymm (next_unique D hef)
    (next_unique D hef.symm)))

/-- Left labels are original edges and right labels run along chains. -/
def comb : Tree (Fin (Size n E)) (E ⊕ E) where
  src := Sum.elim (fun e => code D (.inr e)) (fun e => code D (prev D e))
  dst := Sum.elim (fun e => top D (D.dst e)) (fun e => code D (.inr e))
  down := by
    rintro (e | e)
    · apply code_lt
      change 2 * (D.src e).val + 1 < 2 * (D.dst e).val
      have := D.down e
      omega
    · exact prev_lt D e
  single := by
    rintro (e|e) (f|f) h
    · exact congrArg Sum.inl (D.single (Sum.inl.inj ((code D).injective h)))
    · cases (code D).injective h
    · cases (code D).injective h
    · exact congrArg Sum.inr (Sum.inr.inj ((code D).injective h))

/-- A vertex has at most one original child edge and at most one
chain successor. -/
theorem binary (v : Fin (Size n E)) :
    (univ.filter fun e => (comb D).src e = v).card ≤ 2 := by
  let S := univ.filter fun e => (comb D).src e = v
  let side : E ⊕ E → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have hi : Set.InjOn side (↑S : Set (E ⊕ E)) := by
    intro i hi j hj he
    have eq := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    rcases i with e|e <;> rcases j with f|f
    · exact congrArg Sum.inl (Sum.inr.inj ((code D).injective eq))
    · cases he
    · cases he
    · exact congrArg Sum.inr (prev_injective D ((code D).injective eq))
  change S.card ≤ 2
  rw [← card_image_of_injOn hi]
  exact (card_le_univ _).trans (by simp)

/-- Every attachment is reachable from the head of its own chain. -/
theorem inside (v : Node n E) : Below (comb D) (top D (base D v)) (code D v) := by
  induction v using WellFounded.induction
    (InvImage.wf (fun w => code D w) wellFounded_lt) with
  | h v ih =>
    cases v with
    | inl v => exact .self
    | inr e =>
      have hp := ih (prev D e) (prev_lt D e)
      rw [prev_base] at hp
      exact Below.down (D := comb D) (.inr e) hp

/-- Lift an original path, following each chain as far as necessary. -/
theorem lift {u v : Fin n} (h : Below D u v) : Below (comb D) (top D u) (top D v) := by
  induction h with
  | self => exact .self
  | down e _ ih =>
    exact Below.down (D := comb D) (.inl e) (Geometry.below_trans ih (inside D (.inr e)))

def contract (v : Fin (Size n E)) := base D ((code D).symm v)

@[simp] theorem contract_code (v : Node n E) : contract D (code D v) = base D v := by
  simp [contract]

@[simp] theorem contract_top (v : Fin n) : contract D (top D v) = v := by
  rw [top,contract_code]
  rfl

/-- Each new edge contracts to a stationary step. -/
theorem descend {u v : Fin (Size n E)} (h : Below (comb D) u v) :
    Below D (contract D u) (contract D v) := by
  induction h with
  | self => exact .self
  | down e _ ih =>
    cases e with
    | inl e =>
      change Below D _ (contract D (code D (.inr e))) at ih
      change Below D _ (contract D (top D (D.dst e)))
      rw [contract_code] at ih
      rw [contract_top]
      exact Below.down e ih
    | inr e =>
      change Below D _ (contract D (code D (prev D e))) at ih
      change Below D _ (contract D (code D (.inr e)))
      rw [contract_code, prev_base] at ih
      rw [contract_code]
      exact ih

theorem top_iff (u v : Fin n) : Below (comb D) (top D u) (top D v) ↔ Below D u v := by
  refine ⟨fun h => ?_,lift D⟩
  simpa only [contract_top] using descend D h

theorem rooted {r : Fin n} (hr : ∀ v, Below D r v) :
    ∀ w, Below (comb D) (top D r) w := by
  intro w
  obtain ⟨v,rfl⟩ := (code D).surjective w
  exact Geometry.below_trans (lift D (hr _)) (inside D v)

end WTAP.BinaryExpansion
end
#print axioms WTAP.BinaryExpansion.binary
#print axioms WTAP.BinaryExpansion.rooted
#print axioms WTAP.BinaryExpansion.top_iff
