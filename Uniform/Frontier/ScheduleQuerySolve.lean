module

public import Uniform.Frontier.ScheduleQuery
public import Uniform.Frontier.SolverSpec

@[expose] public section


/-!
Run a uniform solver on the computed schedule LP. Its output follows
the original column order, including all slack variables. The solver
contract only requires correctness on feasible systems.
-/
namespace WTAP.Frontier.ScheduleQuery
open WTAP.Time ScheduleData Trimming Turing.MultiTapeTM ComputableInPolyTime

def run (solve : Decision.Data → List ℚ) (select : Context → Pricing) :=
  solve ∘ data select

def solveSelected (solve : Decision.Data → List ℚ) (select : Context → Pricing) :=
  run solve select ∘ context

def solveElementary (solve : Decision.Data → List ℚ) := solve ∘ elementary
def solveStrong (solve : Decision.Data → List ℚ) := solve ∘ strong

variable {solve : Decision.Data → List ℚ} {select : Context → Pricing}

section Cost
variable (hs : ComputableInPolyTime solve Decision.dataEnc (encList encRat))
include hs

theorem run_time (h : ComputableInPolyTime select contextEnc pricingEnc) :
    ComputableInPolyTime (run solve select) contextEnc (encList encRat) :=
  hs.comp (data_time h)

theorem solveSelected_time (h : ComputableInPolyTime select contextEnc pricingEnc) :
    ComputableInPolyTime (solveSelected solve select) encBits (encList encRat) :=
  (run_time hs h).comp context_time

theorem solveElementary_time :
    ComputableInPolyTime (solveElementary solve) encBits (encList encRat) :=
  hs.comp elementary_time

theorem solveStrong_time :
    ComputableInPolyTime (solveStrong solve) encBits (encList encRat) :=
  hs.comp strong_time
end Cost

variable (I : Input) [DecidableEq (Piece I)]

def Solution (m : Schedule.Mode (Fin I.e)) (xs : List ℚ) : Prop :=
  ∃ q : Column I → ℚ, xs = (columns I).map q ∧
    ((table I).compile m).system.feasible (Schedule.System.cast q) ∧
    BinarySystem.Rigid ((table I).compile m).system.mat (Schedule.System.cast q)

theorem decision_spec {oracle : Decision.Data → Bool} (hd : Decision.Decides oracle)
    (m : Schedule.Mode (Fin I.e)) (h : select (context I.raw) = pricing I m) :
    oracle (selected select I.raw) = true ↔ ∃ x, ((table I).compile m).system.feasible x := by
  rw [selected_spec I m h]
  exact hd _ _ _ (columns_enum I).1 (columns_enum I).2 (rows_enum I).1 (rows_enum I).2

variable (hs : Decision.Solves solve)
include hs

theorem solveSelected_spec (m : Schedule.Mode (Fin I.e))
    (h : select (context I.raw) = pricing I m)
    (hf : ∃ x, ((table I).compile m).system.feasible x) :
    Solution I m (solveSelected solve select I.raw) := by
  change Solution I m (solve (selected select I.raw))
  rw [selected_spec I m h]
  exact hs _ _ _ (columns_enum I).1 (columns_enum I).2 (rows_enum I).1 (rows_enum I).2 hf

theorem solveElementary_spec
    (hf : ∃ x, ((table I).compile .elementary).system.feasible x) :
    Solution I .elementary (solveElementary solve I.raw) :=
  solveSelected_spec (select := fun _ => (false,[])) I hs .elementary rfl hf

theorem solveStrong_spec
    (hf : ∃ x, ((table I).compile (Selection.strongMode I)).system.feasible x) :
    Solution I (Selection.strongMode I) (solveStrong solve I.raw) :=
  solveSelected_spec I hs (Selection.strongMode I) (Selection.select_spec I) hf

#print axioms decision_spec
#print axioms solveSelected_time
#print axioms solveSelected_spec
#print axioms solveElementary_time
#print axioms solveElementary_spec
#print axioms solveStrong_time
#print axioms solveStrong_spec
end WTAP.Frontier.ScheduleQuery
