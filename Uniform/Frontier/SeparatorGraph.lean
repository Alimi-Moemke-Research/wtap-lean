module

public import Uniform.Frontier.SeparatorCore
public import Uniform.Frontier.SeparatorParity

@[expose] public section

/-! Conversion of signed difference columns into labelled graph incidences.
The artificial vertex comes first in the encoding. Empty columns are loops
there, and a column of support one joins its endpoint to that vertex. -/
noncomputable section
namespace WTAP.Frontier.Separator
open Finset WTAP.Local WTAP.Local.Separation Signed
open scoped Classical
variable {E L : Type} {n m : ℕ}

def vertex (ed : Fin n ≃ E) : Option E ≃ Fin (n+1) :=
  (Equiv.optionCongr ed.symm).trans (finSuccEquiv n).symm

def labels (lab : Fin m ≃ L) (ed : Fin n ≃ E) : L ⊕ E ≃ Fin (m+n) :=
  (Equiv.sumCongr lab.symm ed.symm).trans finSumFinEquiv

variable (ed : Fin n ≃ E)

@[simp] theorem vertex_none : vertex ed none = 0 := rfl
@[simp] theorem vertex_some (e : E) : vertex ed (some e) = (ed.symm e).succ := rfl

variable [LinearOrder E]

scoped instance optionOrder : LinearOrder (Option E) :=
  { (inferInstance : LinearOrder (WithBot E)) with toDecidableEq := inferInstance }

def atIndex (i : ℕ) : Option E :=
  if h : i < n+1 then (vertex ed).symm ⟨i,h⟩ else none

omit [LinearOrder E] in
@[simp] theorem atIndex_vertex (x : Option E) :
    atIndex ed (vertex ed x).val = x := by
  rw [atIndex,dite_eq_left (vertex ed x).isLt,Fin.eta,Equiv.symm_apply_apply]

def ends (C : Finset (Option E)) (b : Bool) : Option E :=
  atIndex ed (if b then ParityCut.second (Flow.mask (vertex ed) C)
    else ParityCut.first (Flow.mask (vertex ed) C))

theorem ends_spec (C : Finset E) (hc : C.card ≤ 2) :
    ((vertex ed (ends ed (extend C) false)).val,(vertex ed (ends ed (extend C) true)).val) =
      (ParityCut.first (Flow.mask (vertex ed) (extend C)),
       ParityCut.second (Flow.mask (vertex ed) (extend C))) ∧
    ∀ W : Finset (Option E),
    (¬(ends ed (extend C) false ∈ W ↔ ends ed (extend C) true ∈ W)) ↔
      Odd (extend C ∩ W).card := by
  have h : (extend C).card = 0 ∨ (extend C).card = 2 := by
    simp only [card_extend,Nat.odd_iff]
    split <;> omega
  rcases h with hz|ht
  · have hh : ParityCut.terminals (Flow.mask (vertex ed) (extend C)) = [] :=
      List.length_eq_zero_iff.mp ((ParityCut.count_mask (vertex ed) (extend C)).trans hz)
    simp only [ends,ParityCut.first,ParityCut.second,hh]
    have hn : atIndex ed 0 = none := atIndex_vertex ed none
    simp [hn,card_eq_zero.mp hz]
  · obtain ⟨s,hs,t,ht',hne,ha,hb⟩ := ParityCut.select_pair (vertex ed) (extend C) ht.ge
    have he : ({s,t} : Finset (Option E)) = extend C :=
      eq_of_subset_of_card_le (insert_subset hs (singleton_subset_iff.mpr ht')) (by simp [ht,hne])
    simp only [ends,ha,hb,Bool.false_eq_true,ite_false,ite_true,atIndex_vertex]
    refine ⟨trivial,fun W => ?_⟩
    rw [← he]
    by_cases hx : s ∈ W <;> by_cases hy : t ∈ W <;>
      simp [insert_inter_of_mem,insert_inter_of_notMem,
        singleton_inter_of_notMem,hx,hy,hne,Nat.odd_iff]

variable [Fintype E] (P : L → Finset E) (U : E → E → ℤ)

def network : Graph (Option E) (L ⊕ E) where
  ends j := ends ed (extend (oddSet (matrix P U j)))
  terminals := extend (oddSet (rhs U))
  even := even_extend _

def decode (U : E → E → ℤ) (W : Finset (Option E)) := parityRows U (side W)

theorem decode_onto (hu : Function.Surjective (parityRows U)) :
    Function.Surjective (decode U) := by
  intro B
  obtain ⟨S,hs⟩ := hu B
  exact ⟨S.image some,by rw [decode,side_image,hs]⟩

theorem terminal (W : Finset (Option E)) :
    (network ed P U).tCut W ↔ Odd (decode U W).card := by
  rw [decode,← odd_rhs,odd_sum,← extend_side]
  rfl

theorem crosses (ha : Sparse univ (matrix P U)) (W : Finset (Option E)) (j : L ⊕ E) :
    (network ed P U).crosses W j ↔ Odd (∑ e ∈ side W, matrix P U j e) := by
  rw [odd_sum,← extend_side]
  exact (ends_spec ed _ (oddSet_small _ j ha)).2 W

theorem link_crosses (ha : Sparse univ (matrix P U)) (W : Finset (Option E)) (l : L) :
    (network ed P U).crosses W (.inl l) ↔ Odd (P l ∩ decode U W).card := by
  rw [crosses ed P U ha]
  simp only [matrix,Sum.elim_inl]
  rw [sum_comm,odd_sum,inter_comm]
  rfl

theorem slack_crosses (ha : Sparse univ (matrix P U)) (W : Finset (Option E)) (e : E) :
    (network ed P U).crosses W (.inr e) ↔ e ∈ decode U W := by
  rw [crosses ed P U ha]
  simp only [matrix,Sum.elim_inr,decode,parityRows,mem_filter,mem_univ,true_and,
    sum_neg_distrib,Int.odd_iff]
  omega

#print axioms ends_spec
#print axioms link_crosses
#print axioms slack_crosses
end WTAP.Frontier.Separator
