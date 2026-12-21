module

public import Uniform.Frontier.History
public import Run.ExpandSpec

@[expose] public section

/-!
Project the law on trimmed pieces and select a cheapest supported mask.
The machine runs in polynomial bit time on all inputs. Its guarantee
can be restricted to a subclass of trees, so the binary visit algorithm
does not need to be correct before expansion.
-/
namespace WTAP.Frontier.History
open WTAP.Time Trimming Turing.MultiTapeTM

variable {s : Context → Tape} {β : ℝ}

/-- Projection only uses the parent relation provided by the input table. -/
theorem distribution_at (I : Input)
    (h : SolvedIn I β (realOrder I) (Trace.parent I) (s (context I.raw))) :
    Good I β (distribution s I.raw) := by
  obtain ⟨D,d,p,a,m⟩ := h
  change Good I β (Codec.finalize (I.raw,parents I.raw,s (context I.raw)))
  rw [realParents]
  exact Codec.finalize_good I β (Trace.parent I) p a m

theorem distribution_time_of_context (ht : ComputableInPolyTime s contextEnc encBits) :
    ComputableInPolyTime (distribution s) encBits encBits :=
  Codec.finalize_time.comp (ComputableInPolyTime.id'.prod (generate_time s ht))

theorem binary_cost (ht : ComputableInPolyTime s contextEnc encBits)
    (hs : ∀ I : Input, Expand.Binary I →
      SolvedIn I β (realOrder I) (Trace.parent I) (s (context I.raw))) :
    ComputableInPolyTime (weighted s) encBits encBits ∧ Expand.Spec (weighted s) β :=
  ⟨Cost.weighted_time (distribution_time_of_context ht),
   fun I hI c hc => Cost.weighted_spec I (distribution_at I (hs I hI)) c hc⟩

#print axioms binary_cost
end WTAP.Frontier.History
