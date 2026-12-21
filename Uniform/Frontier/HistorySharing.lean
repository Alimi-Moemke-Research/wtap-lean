module

public import Uniform.Frontier.History
public import Uniform.Frontier.TraceBill

@[expose] public section

/-!
Reduce the end-to-end bit machine proof to the shared purchase at one
vertex. The constants for the compression budget are uniform over all
inputs, schedules, and visits. They are never supplied on the tape.
-/
namespace WTAP.Frontier.History
open WTAP.Time WTAP.Time.Selection.Rational Trimming Turing.MultiTapeTM

def controller (share : Sharing.Job → Compress.Table) (n b : Bill) (c e : ℕ)
    (select : Context → ScheduleData.Pricing) :=
  solve (Trace.advance share) (Trace.bill c e n b) select

variable {share : Sharing.Job → Compress.Table} {n b : Bill}

theorem elementary_of_sharing (hf : ComputableInPolyTime share Sharing.jobEnc Compress.tableEnc)
    (hn : Affordable n) (hb : Affordable b)
    (h : ∀ (I : Input) (z : Allocation.Prepared), Allocation.Cleared I .elementary z →
      Trace.Shares share n b I z 0.606 (Trace.elementaryGain I)) :
    ∃ c e, Complete (controller share n b c e elementarySelect) 1.898 := by
  obtain ⟨c,e,factor⟩ := Trace.factors
  exact ⟨c,e,elementary (Trace.advance_time hf) (Trace.bill_time c e hn hb)
    (fun I z hz => Trace.cleared_visit factor hz (h I z hz))⟩

theorem strong_of_sharing (ht : Cert.IntCheck.accepted = true)
    (hf : ComputableInPolyTime share Sharing.jobEnc Compress.tableEnc)
    (hn : Affordable n) (hb : Affordable b)
    (h : ∀ (I : Input) (z : Allocation.Prepared), Allocation.Cleared I (Selection.strongMode I) z →
      Trace.Shares share n b I z Strong.g (Trace.strongGain I)) :
    ∃ c e, Complete (controller share n b c e Selection.select) (93333/50000) := by
  obtain ⟨c,e,factor⟩ := Trace.factors
  exact ⟨c,e,strong ht (Trace.advance_time hf) (Trace.bill_time c e hn hb)
    (fun I z hz => Trace.cleared_visit factor hz (h I z hz))⟩

/-- Both machines are uniform in the raw input and the weighted machine
uses the output of the distribution machine for each objective. -/
theorem Complete.machines {s : Context → Tape} (h : Complete s (93333/50000)) :
    ComputableInPolyTime (distribution s) encBits encBits ∧
    (∀ I : Input, Good I (93333/50000) (distribution s I.raw)) ∧
    ComputableInPolyTime (weighted s) encBits encBits ∧
    ∀ (I : Input) (c : Fin I.l → ℚ), (∀ i, 0 ≤ c i) →
      WTAP.Time.Selection.Rational.solution I c (weighted s (I.raw ++ encode c)) :=
  ⟨h.distribution_time,h.good,h.weighted_time,h.solution⟩

#print axioms elementary_of_sharing
#print axioms strong_of_sharing
#print axioms Complete.machines
end WTAP.Frontier.History
