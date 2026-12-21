module

public import Uniform.Frontier.OfferChoice
public import Uniform.Frontier.RealIntegral

@[expose] public section

/-!
The actual augmented separator table has an odd-integral path relation.
Consequently any correct separator yields the conditional law for each
fresh mark assignment.
-/
noncomputable section
namespace WTAP.Frontier.Offer
open WTAP.Time

variable (I : Input) (v : Raw.Vertices I)

theorem integral : Local.OddIntegral (Local.augment (path I v)) :=
  Local.Signed.odd_integral _ _ (Local.Signed.differences_inj (Raw.tree I) v) (sparse I v)

theorem choice_spec (marks : MarksAt I v) (C : Active.KernelBound)
    (lab : Fin (Fintype.card (Sharing.Count I v ⊕ Fin I.e)) ≃ (Sharing.Count I v ⊕ Fin I.e))
    {s : Decomp.Sep (Sharing.Count I v ⊕ Fin I.e) (Fin I.e)}
    (hs : Decomp.IsSep (Local.augment (path I v)) s) :
    Decomp.CorrectChoice C (path I v) (budget I v marks) (dimension I v) (scale I).size
      (Decomp.compute C lab (path I v) s (scale I) (dimension I v) (scale I).size
        (numerator I v marks)) :=
  compute_spec I v marks C lab (integral I v) hs

#print axioms integral
#print axioms choice_spec
end WTAP.Frontier.Offer
end
