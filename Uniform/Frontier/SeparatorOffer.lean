module

public import Uniform.Frontier.SeparatorActive
public import Uniform.Frontier.ActiveRecord
public import Uniform.Frontier.Offer

@[expose] public section

/-!
The active walk can use the separator on the exact incidence data
issued for each visit. Original columns appear before singleton columns.
-/
namespace WTAP.Frontier.Active
open WTAP.Time Decomp WTAP.Local.Signed

def sumLab (p n : ℕ) : Fin (Fintype.card (Fin p ⊕ Fin n)) ≃ (Fin p ⊕ Fin n) :=
  (finCongr (by simp : Fintype.card (Fin p ⊕ Fin n) = p+n)).trans finSumFinEquiv.symm

variable {p n : ℕ}

theorem sum_vec (x : Decomp.Data (Fin p ⊕ Fin n)) :
    Separator.vec finSumFinEquiv.symm x = Separator.vec (sumLab p n) x :=
  (Separator.relabel_vec finSumFinEquiv.symm x).symm

theorem sum_pack (x : Extract (Fin p ⊕ Fin n)) :
    pack finSumFinEquiv.symm x = pack (sumLab p n) x :=
  Prod.ext (Separator.relabel_list finSumFinEquiv.symm
    (fun l : Fin p ⊕ Fin n => decide (l ∈ x.S))).symm rfl

theorem sum_faithful (P : Fin p → Finset (Fin n)) (U : Fin n → Fin n → ℤ)
    (ha : Sparse Finset.univ (Local.Signed.matrix (Local.augment P) U))
    (hu : Function.Surjective (parityRows U)) :
    ∃ s, Faithful (Local.augment P) (sumLab p n) Separator.run
      (Separator.encode (Local.augment P) U finSumFinEquiv.symm (Equiv.refl _)) s :=
  Separator.faithful _ _ finSumFinEquiv.symm (Equiv.refl _) ha hu

theorem offer_faithful (I : Input) (v : Raw.Vertices I) :
    ∃ s, Faithful (Local.augment (Offer.path I v))
      (sumLab (Sharing.freshList I v).length I.e) Separator.run (Offer.matrix I v) s :=
  sum_faithful _ _ (Offer.sparse I v) (Local.Separation.parityRows_surjective (Raw.tree I) v)

#print axioms sum_faithful
#print axioms offer_faithful
end WTAP.Frontier.Active
