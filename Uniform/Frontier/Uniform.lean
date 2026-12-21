module

public import Uniform.Frontier.ActiveSolve
public import Uniform.Frontier.PurchaseShares

@[expose] public section

/-!
One fixed multitape rounding program and its cost selector. The fixed
finite certificate is used by the correctness proof only. No solver,
schedule, labelled order, distribution or execution is an input.
-/
namespace WTAP.Frontier.Main
open WTAP.Time WTAP.Time.Selection.Rational Trimming Turing.MultiTapeTM

theorem controller (h : Cert.IntCheck.accepted = true) :
    ∃ f : Context → Tape, History.Complete f (93333/50000) := by
  obtain ⟨s,ht,hs⟩ := Active.solver_exists
  obtain ⟨c,e,hw⟩ := Purchase.complete h ht hs
  exact ⟨_,hw⟩

theorem machines (h : Cert.IntCheck.accepted = true) :
    ∃ round : Tape → Tape,
      ComputableInPolyTime round encBits encBits ∧
      (∀ I : Input, Good I (93333/50000) (round I.raw)) ∧
      ComputableInPolyTime (Cost.weighted round) encBits encBits ∧
      ∀ (I : Input) (c : Fin I.l → ℚ), (∀ i, 0 ≤ c i) →
        WTAP.Time.Selection.Rational.solution I c
          (Cost.weighted round (I.raw ++ encode c)) := by
  obtain ⟨f,hf⟩ := controller h
  exact ⟨History.distribution f,hf.machines⟩

#print axioms controller
#print axioms machines
end WTAP.Frontier.Main
