module

public import Uniform.Frontier.RealChoice
public import Uniform.Frontier.RealInputMode
public import Uniform.Frontier.RealTrimMatchRaw
public import Uniform.Frontier.RealQueryOrder

@[expose] public section

/-!
The rows computed for the strong mode satisfy all schedule inequalities
and the fork compatibility equations on the original input.
-/
namespace WTAP.Frontier.Selection
open WTAP.Time Price Trimming

variable (I : Input)

theorem strong_rows :
    let rows := (realTable I).rows (Raw.tree I) (List.finRange I.e)
    Rows (Raw.tree I) (realCounts I) rows ∧ Compatible (Raw.tree I) rows :=
  (realTable_correct I).rows (List.finRange I.e) (Raw.realCut I) (Raw.key_injective I)
    (Raw.realOrdered I) (fun i => by simp)

theorem strong_allowed :
    (strongMode I).allowed (Raw.tree I)
      (Geometry.counts (Raw.realArms I) (Raw.realCut I) (Raw.key_injective I)) := by
  rw [RealQuery.strongMode_eq]
  exact (strong_rows I).1

#print axioms strong_rows
#print axioms strong_allowed
end WTAP.Frontier.Selection
