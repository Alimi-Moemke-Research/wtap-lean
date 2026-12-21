module

public import Uniform.Frontier.PruneTime
public import Uniform.Frontier.PruneSpec
public import Uniform.Frontier.LinearSpec
public import Uniform.Frontier.RecoveryMath
public import Uniform.Frontier.SolverSpec

@[expose] public section

/-!
From a decision procedure to a rigid rational schedule. On a feasible
input, pruning leaves equalities with a unique real solution. Rational
elimination then recovers that point in the original column order.
-/
namespace WTAP.Frontier.Decision
open Turing.MultiTapeTM

def recover (oracle : Data → Bool) (z : Data) : List ℚ :=
  Linear.run (Prune.run oracle z)

variable {oracle : Data → Bool}

theorem recover_time (ht : ComputableInPolyTime oracle dataEnc encBool) :
    ComputableInPolyTime (recover oracle) dataEnc (encList encRat) :=
  Linear.run_time.comp (Prune.run_time ht)

theorem recover_spec (hd : Decides oracle) : Solves (recover oracle) := by
  intro I J _ _ _ cols rows A hc mc hr mr hf
  obtain ⟨S,hS,hm,he⟩ := Prune.run_spec cols rows A hd hc mc hr mr hf
  obtain ⟨x,hx,hg,ht,hu⟩ := A.recovery S hS hm
  obtain ⟨hn,ha⟩ := Prune.colsRows_enum cols rows hc mc hr mr
  obtain ⟨q,hq,hcast⟩ := Linear.run_spec cols (Prune.colsRows rows cols)
    (A.restrict S) hc mc hn ha x ht hu
  refine ⟨q,?_,?_⟩
  · rw [recover,he,hq]
  · rw [hcast]
    exact ⟨hx,hg⟩

#print axioms recover_time
#print axioms recover_spec
end WTAP.Frontier.Decision
