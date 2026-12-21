module

public import Uniform.Frontier.RealIntegralReduction
public import Uniform.Frontier.RealIntegralPerturb
public import Uniform.Frontier.RealIntegralRigid
public import Uniform.Frontier.RealIntegralContract
public import Uniform.Frontier.RealIntegralCouple
public import Uniform.Frontier.RealIntegralGlue

@[expose] public section


/-! Signed degree integrality with odd cuts. The outer induction contracts
a tight odd set. The inner perturbation lemma reduces the claim to rigid points. -/
noncomputable section
namespace WTAP.Local.Signed
open Finset
open scoped Classical

theorem degree (V K : Type) [Fintype V] [Fintype K] : DegreeTheorem V K := by
  intro H
  induction hc : H.card using Nat.strong_induction_on generalizing H with
  | ind n ih =>
    intro A b x hA hx
    refine of_rigid H A b ?_ x hx
    intro y hy hr
    by_cases h : Splittable H A b y
    · obtain ⟨S,ht,hs,hlt⟩ := h
      obtain ⟨R,A',b',a,hl,hA',hy',ha,hg,hu,ho,hb⟩ := contract hA hy ht hs
      obtain ⟨D,hd,md⟩ := ih _ (hlt.trans_eq hc) S rfl A b y (restrict_sparse hA ht.1)
        (restrict_feasible hy ht.1)
      obtain ⟨F,hf,mf⟩ := ih _ (hl.trans_eq hc) R rfl A' b' y hA' hy'
      obtain ⟨G,he,hm,hn⟩ := couple ht.2.1 ht.2.2 D F hd (crossing_one ha hg hu F hf) md mf
      exact glue ho hb D F hd hf G he hm hn
    · exact unsplit_rigid hA hy hr h

variable {E L : Type} [DecidableEq E] [Fintype E] [Fintype L]

/-- Every odd-cut feasible vector has an exact integral decomposition when
the signed change of rows is injective with sparse transformed columns. -/
theorem odd_integral (P : L → Finset E) (U : E → E → ℤ)
    (hU : Function.Injective (transform U)) (hA : Sparse univ (matrix P U)) :
    OddIntegral P :=
  odd_of_degree P U hU hA (degree E (L ⊕ E))

open WTAP.Price

omit [Fintype L] in
/-- Path labels with a common apex admit exact decomposition after augmentation. -/
theorem apex_integral {n : ℕ} {D : Tree (Fin n) E} (v : Fin n) (A : Arms D L)
    {I : Type} [Fintype I] (label : I → L) (hv : ∀ i, A.birth (label i) = v) :
    OddIntegral (augment (Geometry.path A ∘ label)) :=
  odd_integral _ _ (differences_inj D v) (sparse_at_apex v A label hv)

end WTAP.Local.Signed
end
