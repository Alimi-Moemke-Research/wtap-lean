module

public import Uniform.Frontier.SeparatorSpec
public import Uniform.Frontier.ActiveWalkSpec

@[expose] public section

/-!
Interface to the active-set algorithm. The physical label list can have
any length determined by an equivalence with the semantic label type.
Reindexing the same list by the cardinal changes no bits.
-/
namespace WTAP.Frontier.Separator
open WTAP.Time WTAP.Local.Signed

variable {E L : Type} {n m : ℕ} [Fintype L]

def relabel (lab : Fin m ≃ L) : Fin (Fintype.card L) ≃ L :=
  (finCongr ((Fintype.card_congr lab).symm.trans (Fintype.card_fin m))).trans lab

theorem relabel_list {α : Type} (lab : Fin m ≃ L) (f : L → α) :
    (List.ofFn fun i => f (relabel lab i)) = List.ofFn fun j => f (lab j) := by
  have he := (Fintype.card_fin m).symm.trans (Fintype.card_congr lab)
  subst m
  rfl

theorem relabel_vec (lab : Fin m ≃ L) (x : Decomp.Data L) :
    vec (relabel lab) x = vec lab x :=
  Prod.ext rfl (relabel_list lab (fun l => x (some l)))

variable [LinearOrder E] [Fintype E] [DecidableEq L]
    (P : L → Finset E) (U : E → E → ℤ)
    (lab : Fin m ≃ L) (ed : Fin n ≃ E)

omit [Fintype E] [DecidableEq L] in
theorem relabel_encode :
    encode P U (relabel lab) ed = encode P U lab ed := by
  simp only [encode,relabel_list lab (fun l => Flow.mask ed.symm (P l))]

theorem faithful (ha : Sparse Finset.univ (matrix P U)) (hu : Function.Surjective (parityRows U)) :
    ∃ s, Active.Faithful P (relabel lab) run (encode P U lab ed) s := by
  rw [← relabel_encode P U lab ed]
  obtain ⟨s,hs,eq⟩ := run_spec P U (relabel lab) ed ha hu
  exact ⟨s,List.length_ofFn,(Fintype.card_fin n).symm.trans (Fintype.card_congr ed),eq,hs⟩

#print axioms faithful
end WTAP.Frontier.Separator
