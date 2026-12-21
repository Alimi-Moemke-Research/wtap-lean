module

public import Uniform.Frontier.ActiveSolve
public import Uniform.Frontier.BinaryApex

@[expose] public section

/-!
The binary local solver acts on unnormalized integer offers. Its output
denominator is the input denominator times a factor bounded in terms of
the local dimension alone. This is the bound needed after weighting by
the probability of the parent atom.
-/
namespace WTAP.Frontier.ExactLocal
open WTAP.Time

def Solves (s : Purchase.Solver) : Prop :=
  ∀ (I : Input) (v : Raw.Vertices I),
    (Finset.univ.filter fun e => (Raw.tree I).src e = v).card ≤ 2 →
    ∀ (d : ℕ) (z : Sharing.Count I v → ℤ) (y : Sharing.Count I v → ℝ),
      0 < d → (∀ l, 0 ≤ y l) → (∀ l, (z l : ℝ) = d * y l) →
      ∃ Q : Decomp.Choice (Sharing.Count I v),
        s (Offer.matrix I v,d,Offer.dimension I v,d.size,List.ofFn z) = Purchase.code Q ∧
        Q.entries.length ≤ Offer.dimension I v ∧
        (∃ k : ℕ, 0 < k ∧ k ≤ 2^(Offer.dimension I v * Offer.dimension I v) ∧ Q.denom = d*k) ∧
        ∃ K : Algorithm.ChoiceList (Sharing.Count I v) (Offer.dimension I v)
          (d.size + Offer.dimension I v * Offer.dimension I v),
          Decomp.Represents Q K ∧ (∀ l, K.list.prob (fun S => l ∈ S) ≤ y l) ∧
          ∀ e, min (Local.load (Offer.path I v) y e) 1 ≤
            K.list.prob (fun S => Local.Hits (Offer.path I v) S e)

end WTAP.Frontier.ExactLocal
