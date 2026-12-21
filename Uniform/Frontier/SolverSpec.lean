module

public import Uniform.Frontier.DecisionInput

@[expose] public section


/-!
The schedule compiler needs a rigid rational solution on feasible inputs.
The decision procedure separately detects inconsistent systems.
-/
namespace WTAP.Frontier.Decision
open WTAP.Time

def Solves (solve : Data → List ℚ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] (cols : List I) (rows : List J)
    (A : Schedule.System I J), cols.Nodup → (∀ i, i ∈ cols) →
      rows.Nodup → (∀ j, j ∈ rows) → (∃ x, A.feasible x) →
      ∃ q : I → ℚ, solve (encode cols rows A) = cols.map q ∧
        A.feasible (Schedule.System.cast q) ∧ BinarySystem.Rigid A.mat (Schedule.System.cast q)

end WTAP.Frontier.Decision
