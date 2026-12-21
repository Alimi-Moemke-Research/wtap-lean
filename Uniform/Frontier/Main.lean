module

public import Uniform.Frontier.Uniform
public import Uniform.Frontier.Tidy
public import Uniform.Frontier.Tight

@[expose] public section

/-!
The uniform bit-time theorem for WTAP rounding. The fixed numerical
test is discharged separately. Both machines have polynomial time and
space bounds on all tapes, including the cost of clearing scratch space.
Correctness is stated for the original feasible rational inputs.
-/
namespace WTAP.Frontier.Main
open WTAP.Time WTAP.Time.Selection.Rational

/-- A single distribution machine works for every input and every
future objective. The weighted machine selects from precisely that
distribution. It takes the extra objective bits as a suffix. -/
theorem uniform (h : Cert.IntCheck.accepted = true) :
    ∃ round : Tape → Tape,
      TidyPolyTime round ∧
      (∀ I : Input, Tight I (93333/50000) (round I.raw)) ∧
      TidyPolyTime (Cost.weighted round) ∧
      ∀ (I : Input) (c : Fin I.l → ℚ), (∀ i, 0 ≤ c i) →
        let y := Cost.weighted round (I.raw ++ encode c)
        y = Cost.select (unary I.l ++ encode c ++ round I.raw) ∧
        WTAP.Time.Selection.Rational.solution I c y := by
  obtain ⟨f,hf⟩ := controller h
  exact ⟨History.distribution f,tidy hf.distribution_time,tight hf,tidy hf.weighted_time,
    fun I c hc => ⟨Cost.weighted_eq _ I c,hf.solution I c hc⟩⟩

#print axioms uniform
end WTAP.Frontier.Main
