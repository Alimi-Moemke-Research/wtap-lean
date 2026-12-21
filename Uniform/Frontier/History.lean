module

public import Uniform.Frontier.HistorySpec
public import Uniform.Frontier.Trace
public import Uniform.Frontier.CostWeighted

@[expose] public section

/-!
The controller prepares the schedule once, iterates the visit over all
vertices, and serializes the final law. Projection and reduction produce
the distribution on original links. Cost selection reads this same
distribution even if the objective has arbitrarily long coefficients.
-/
namespace WTAP.Frontier.History
open WTAP.Time WTAP.Time.Selection.Rational Trimming Turing.MultiTapeTM

def solve (f : Visit) (cost : Bill) (select : Context → ScheduleData.Pricing)
    (x : Context) : Tape :=
  pack f cost (x,Allocation.prepare select x)

def distribution (s : Context → Tape) := rounded (generate s)
def weighted (s : Context → Tape) := Cost.weighted (distribution s)

structure Complete (s : Context → Tape) (β : ℝ) : Prop where
  time : ComputableInPolyTime s contextEnc encBits
  solved : ∀ I : Input, SolvedIn I β (realOrder I) (Trace.parent I) (s (context I.raw))
  distribution_time : ComputableInPolyTime (distribution s) encBits encBits
  good : ∀ I : Input, Good I β (distribution s I.raw)
  weighted_time : ComputableInPolyTime (weighted s) encBits encBits
  weighted_spec : ∀ (I : Input) (c : Fin I.l → ℚ), (∀ i, 0 ≤ c i) →
    Cost.Solution I β c (weighted s (I.raw ++ encode c))

theorem complete {s : Context → Tape} {β : ℝ}
    (ht : ComputableInPolyTime s contextEnc encBits)
    (hs : ∀ I : Input, SolvedIn I β (realOrder I) (Trace.parent I) (s (context I.raw))) :
    Complete s β := by
  obtain ⟨time,correct⟩ := rounding_of_generator β (generate s) (generate_time s ht)
    (fun I => terminal_of_solved I β (realParents I) (hs I))
  exact ⟨ht,hs,time,correct,Cost.weighted_time time,
    fun I c hc => Cost.weighted_spec I (correct I) c hc⟩

theorem Complete.solution {s : Context → Tape} (h : Complete s (93333/50000))
    (I : Input) (c : Fin I.l → ℚ) (hc : ∀ i, 0 ≤ c i) :
    WTAP.Time.Selection.Rational.solution I c (weighted s (I.raw ++ encode c)) :=
  h.weighted_spec I c hc

variable {f : Visit} {cost : Bill} {select : Context → ScheduleData.Pricing}

theorem solve_time (hf : Fast f) (hc : Affordable cost)
    (ht : ComputableInPolyTime select contextEnc ScheduleData.pricingEnc) :
    ComputableInPolyTime (solve f cost select) contextEnc encBits :=
  (pack_time hf hc).comp (ComputableInPolyTime.id'.prod (Allocation.prepare_time ht))

theorem solved {I : Input} {m : Schedule.Mode (Fin I.e)} {g : ℝ}
    {Φ : Trace.Gain I} {w : Trace.Weights I}
    (hw : Allocation.Paid I m w) (hend : Trace.Finish I m Φ)
    (h : Advances f cost I (Allocation.prepare select (context I.raw)) g Φ w) :
    SolvedIn I (g + 2 * m.μ) (realOrder I) (Trace.parent I)
      (solve f cost select (context I.raw)) := by
  obtain ⟨U,d,h₀,steps,p,_⟩ := pack_spec h
  exact Trace.solved hw h₀ steps hend p

def elementarySelect (_ : Context) : ScheduleData.Pricing := (false,[])

theorem elementary (hf : Fast f) (hc : Affordable cost)
    (h : ∀ (I : Input) (z : Allocation.Prepared), Allocation.Cleared I .elementary z →
      ∃ w, Allocation.Paid I .elementary w ∧
        Advances f cost I z 0.606 (Trace.elementaryGain I) w) :
    Complete (solve f cost elementarySelect) 1.898 := by
  refine complete (solve_time hf hc (ComputableInPolyTime.const (false,[]))) ?_
  intro I
  obtain ⟨w,hw,ha⟩ := h I _ (Allocation.prepare_spec I (select := elementarySelect)
    .elementary rfl trivial)
  obtain ⟨U,d,h₀,steps,p,_⟩ := pack_spec ha
  exact Trace.elementary I hw h₀ steps p

theorem strong (ht : Cert.IntCheck.accepted = true) (hf : Fast f) (hc : Affordable cost)
    (h : ∀ (I : Input) (z : Allocation.Prepared), Allocation.Cleared I (Selection.strongMode I) z →
      ∃ w, Allocation.Paid I (Selection.strongMode I) w ∧
        Advances f cost I z Strong.g (Trace.strongGain I) w) :
    Complete (solve f cost Selection.select) (93333/50000) := by
  refine complete (solve_time hf hc Selection.select_time) ?_
  intro I
  obtain ⟨w,hw,ha⟩ := h I _ (Allocation.strong_prepared I)
  obtain ⟨U,d,h₀,steps,p,_⟩ := pack_spec ha
  exact Trace.strong I ht hw h₀ steps p

#print axioms solved
#print axioms elementary
#print axioms strong
#print axioms Complete.solution
end WTAP.Frontier.History
