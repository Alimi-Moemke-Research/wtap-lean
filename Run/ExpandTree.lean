module

public import Uniform.Frontier.Layout

@[expose] public section

/-!
A rectangular comb for the polynomial-time reduction. Slot i+1 at
each vertex is reserved for old edge i. Leaving unused slots in the
tree keeps the program independent of sorting adjacency lists.
-/
noncomputable section
namespace WTAP.Frontier.Expand
open Time Price Finset Undirected
open scoped Classical

variable {n e : ℕ}

def node (v : Fin n) (i : Fin (e+1)) : Fin (n*(e+1)) := finProdFinEquiv (v,i)

def rootAt (e : ℕ) (v : Fin n) : Fin (n*(e+1)) := node v 0

def first (p : Fin (n*e)) : Fin (n*(e+1)) :=
  node (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2.castSucc

def last (p : Fin (n*e)) : Fin (n*(e+1)) :=
  node (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2.succ

def attach (D : Tree (Fin n) (Fin e)) (i : Fin e) := node (D.src i) i.succ

theorem node_inj {v w : Fin n} {i j : Fin (e+1)} (h : node v i = node w j) :
    v = w ∧ i = j := Prod.mk.inj (finProdFinEquiv.injective h)

theorem last_inj : Function.Injective (@last n e) := by
  intro p q hp
  have hh := node_inj hp
  exact finProdFinEquiv.symm.injective (Prod.ext hh.1 (Fin.succ_injective _ hh.2))

theorem first_inj : Function.Injective (@first n e) := by
  intro p q hp
  have hh := node_inj hp
  exact finProdFinEquiv.symm.injective (Prod.ext hh.1 (Fin.castSucc_injective _ hh.2))

theorem last_ne (v : Fin n) (p : Fin (n*e)) : rootAt e v ≠ last p :=
  fun h => Fin.succ_ne_zero _ (node_inj h).2.symm

def splice {a b : ℕ} {α : Type} (f : Fin a → α) (g : Fin b → α) : Fin (a+b) → α :=
  Fin.addCases (motive := fun _ => α) f g

@[simp] theorem splice_left {a b : ℕ} {α : Type} (f : Fin a → α) (g : Fin b → α) (i : Fin a) :
    splice f g (Fin.castAdd b i) = f i := Fin.addCases_left _

@[simp] theorem splice_right {a b : ℕ} {α : Type} (f : Fin a → α) (g : Fin b → α) (i : Fin b) :
    splice f g (Fin.natAdd a i) = g i := Fin.addCases_right _

variable (D : Tree (Fin n) (Fin e))

theorem attach_lt (i : Fin e) : attach D i < rootAt e (D.dst i) := by
  have h : (D.src i).val + 1 ≤ (D.dst i).val := D.down i
  have hi := Nat.mul_le_mul_left (e+1) h
  rw [Nat.mul_add,Nat.mul_one] at hi
  simp only [attach,rootAt,node,Fin.lt_def,finProdFinEquiv_apply_val,Fin.val_succ,Fin.val_zero]
  omega

def comb : Tree (Fin (n*(e+1))) (Fin (e+n*e)) where
  src := splice (attach D) first
  dst := splice (rootAt e ∘ D.dst) last
  down := by
    intro i
    cases i using Fin.addCases with
    | left i => simpa only [splice_left] using (show attach D i < (rootAt e ∘ D.dst) i from attach_lt D i)
    | right i =>
      rw [splice_right,splice_right]
      simp only [first,last,node,Fin.lt_def,finProdFinEquiv_apply_val,Fin.val_succ,Fin.val_castSucc]
      omega
  single := by
    intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [splice_left,splice_right,Function.comp_apply]
    · exact fun h => congrArg (Fin.castAdd _) (D.single (node_inj h).1)
    · exact fun h => (last_ne _ _ h).elim
    · exact fun h => (last_ne _ _ h.symm).elim
    · exact fun h => congrArg (Fin.natAdd _) (last_inj h)

theorem binary (v : Fin (n*(e+1))) :
    (univ.filter fun i => (comb D).src i = v).card ≤ 2 := by
  let color : Fin (e+n*e) → Bool := splice (fun _ => false) (fun _ => true)
  let S := univ.filter fun i => (comb D).src i = v
  have hi : Set.InjOn color (S : Set (Fin (e+n*e))) := by
    intro i hi j hj h
    have eq := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [color,comb,splice_left,splice_right] at eq h
    · exact congrArg (Fin.castAdd _) (Fin.succ_injective _ (node_inj eq).2)
    · contradiction
    · contradiction
    · exact congrArg (Fin.natAdd _) (first_inj eq)
  change S.card ≤ 2
  rw [← card_image_of_injOn hi]
  exact (card_le_univ _).trans (by simp)

theorem along (v : Fin n) (i : Fin (e+1)) : Below (comb D) (rootAt e v) (node v i) := by
  induction i using Fin.induction with
  | zero => exact .self
  | succ i ih =>
    have step := @Below.down _ _ _ (comb D) (rootAt e v) (Fin.natAdd e (finProdFinEquiv (v,i)))
    simp only [comb,splice_right,last,first,Equiv.symm_apply_apply] at step
    exact step ih

variable {r : Fin n} (hr : ∀ v, Below D r v)

include hr in
theorem connected (v : Fin (n*(e+1))) : Below (comb D) (rootAt e r) v := by
  obtain ⟨⟨u,i⟩,rfl⟩ := finProdFinEquiv.surjective v
  refine Geometry.below_trans ?_ (along D u i)
  induction hr u with
  | self => exact .self
  | down j _ ih =>
    have step := @Below.down _ _ _ (comb D) (rootAt e r) (Fin.castAdd (n*e) j)
    simp only [comb,splice_left,Function.comp_apply] at step
    exact step (Geometry.below_trans ih (along D (D.src j) j.succ))

def edge (i : Fin (e+n*e)) (b : Bool) :=
  if b then (comb D).dst i else (comb D).src i

include hr in
theorem istree : IsTree (edge D) where
  vertex := ⟨rootAt e r⟩
  connected S h := by
    have sameR (v : Fin (n*(e+1))) : S (rootAt e r) ↔ S v := by
      induction connected D hr v with
      | self => rfl
      | down i _ ih => exact ih.trans (h i)
    exact fun u v => (sameR u).symm.trans (sameR v)
  minimal i := by
    refine ⟨Below (comb D) ((comb D).dst i), ?_, ?_⟩
    · intro j h
      exact ⟨Below.down j, fun b => b.up (fun a => h ((comb D).single a)) rfl⟩
    · exact fun c => ((comb D).down i).not_ge ((c _ _).mpr .self).le

end WTAP.Frontier.Expand
end
