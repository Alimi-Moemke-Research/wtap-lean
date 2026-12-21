module

public import Uniform.Frontier.RealSchedulesRows
public import Uniform.Frontier.NumericSpec

@[expose] public section

/-!
Interpret the two integer modes of the schedule compiler in the
real-valued WTAP specification from Time.ScheduleInput.
-/
namespace WTAP.Time.Schedule
open Price
namespace Mode

variable {E : Type} {n : ℕ}

noncomputable def μ : Mode E → ℝ
  | elementary => 0.646
  | strong _ => Strong.μ

noncomputable def k : Mode E → ℝ
  | elementary => 0.05
  | strong _ => Strong.k

noncomputable def P : Mode E → E → ℕ → ℝ → ℝ
  | elementary => fun _ _ q => 0.05*q
  | strong t => fun e i => Branch.P (t e i)

def allowed (D : Tree (Fin n) E) [Fintype E] (c : E → Counts n) : Mode E → Prop
  | elementary => True
  | strong t => Rows D c t

end Mode
end WTAP.Time.Schedule
