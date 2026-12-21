module

public import Uniform.Frontier.LinearField
public import Uniform.Frontier.DecisionInput

@[expose] public section

/-!
Run rational elimination on the restricted system. Multiply each binary
coefficient by the common denominator and keep the integer right side.
-/
namespace WTAP.Frontier.Linear
open WTAP.Time Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.LinearAlgebra.RatTable Cslib.LinearAlgebra.LinearSystemInput Cslib.LinearAlgebra.LinearSolveResult

def system (z : Decision.Data) : LinearSystemInput :=
  ⟨⟨z.2.2.1.length,z.1,z.2.2.2.map fun row =>
    row.map fun b => if b then (z.2.1 : ℚ) else 0⟩,
    z.2.2.1.map fun v : ℕ => (v : ℚ)⟩

def run (z : Decision.Data) : List ℚ := output (system z)

theorem system_time : ComputableInPolyTime system Decision.dataEnc LinearSystemInput.enc := by
  unfold Decision.dataEnc ScheduleData.systemEnc Compress.keysEnc Compress.keyEnc
  polytime [system]

theorem run_time : ComputableInPolyTime run Decision.dataEnc (encList encRat) := by
  have h := ratSolve_computableInPolyTime.comp system_time
  unfold run output
  polytime

#print axioms run_time
end WTAP.Frontier.Linear
