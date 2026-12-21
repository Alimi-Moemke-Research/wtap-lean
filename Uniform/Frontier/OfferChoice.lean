module

public import Uniform.Frontier.Offer
public import Uniform.Frontier.RealDecompFaceApex

@[expose] public section

/-!
The local decomposition guarantee is exactly the conditional law
required by the strong sharing argument, with the original labels.
-/
noncomputable section
namespace WTAP.Frontier.Offer
open WTAP.Time

variable (I : Input) (v : Raw.Vertices I) (marks : MarksAt I v)

theorem localSpec {C : Active.KernelBound} {u b : ℕ} {Q : Decomp.Choice (Sharing.Count I v)}
    (h : Decomp.CorrectChoice C (path I v) (budget I v marks) u b Q) :
    ∃ K : Algorithm.ChoiceList (Sharing.Count I v) u (b+3+u*u), Decomp.Represents Q K ∧
      JointBuy.LocalSpec (Sharing.freshOrder I v) marks K.list :=
  h.witness

theorem compute_spec (C : Active.KernelBound)
    (lab : Fin (Fintype.card (Sharing.Count I v ⊕ Fin I.e)) ≃ (Sharing.Count I v ⊕ Fin I.e))
    (hi : Local.OddIntegral (Local.augment (path I v)))
    {s : Decomp.Sep (Sharing.Count I v ⊕ Fin I.e) (Fin I.e)}
    (hs : Decomp.IsSep (Local.augment (path I v)) s) :
    Decomp.CorrectChoice C (path I v) (budget I v marks) (dimension I v) (scale I).size
      (Decomp.compute C lab (path I v) s (scale I) (dimension I v) (scale I).size
        (numerator I v marks)) :=
  Decomp.compute_spec C lab (scale_pos I) (scale_bits I) (nonneg I v marks)
    (numerator_eq I v marks) hi hs (dimension_eq I v).ge

#print axioms localSpec
#print axioms compute_spec
end WTAP.Frontier.Offer
end
