module

public import Run.ExpandInput
public import Uniform.Frontier.Cost

@[expose] public section

/-! The weighted mask guarantee required only on binary trees. -/
namespace WTAP.Frontier.Expand
open WTAP.Time

def Spec (f : Tape → Tape) (β : ℝ) : Prop :=
  ∀ I : Input, Binary I → ∀ c : Fin I.l → ℚ, (∀ i, 0 ≤ c i) →
    Cost.Solution I β c (f (I.raw ++ Selection.Rational.encode c))

end WTAP.Frontier.Expand
