module

public import Uniform.Frontier.TraceTerminal
public import Uniform.Frontier.RealBranchBridge
public import Uniform.Frontier.ProfileSpec

@[expose] public section

/-!
Sharp and elementary bounds on the exact law packed after the final
visit. The numerical certificate is an explicit hypothesis only for
the sharp bound. The row at each time is the computed branch choice.
-/
noncomputable section
namespace WTAP.Frontier.Trace
open WTAP.Time Trimming Cert.IntCheck

variable (I : Input)

def elementaryGain : Gain I := fun _ _ a z => a * Elementary.W z
def strongGain : Gain I := fun e i => (side (Profiles.rows I e i)).G

theorem elementary_finish : Finish I .elementary (elementaryGain I) :=
  fun e D B hd h => elementary_deficit (realCounts I e) D B hd h

theorem strong_finish (ht : accepted = true) :
    Finish I (Selection.strongMode I) (strongGain I) := by
  intro e D B hd h
  exact Strong.deficit (realCounts I e) D B (fun i => side (Profiles.rows I e i))
    (concrete_tests values ht) (fun i _ => concrete_side values ht _)
    (fun i hi => (Profiles.rows_valid I).domain e ⟨i,hi⟩) hd h

variable {w : Weights I} {U : ℕ → State I} {d : ℕ} {bits : Tape}

theorem elementary (hw : Allocation.Paid I .elementary w)
    (h₀ : U 0 = Law.empty _)
    (hs : ∀ i < I.N, Step I 0.606 (elementaryGain I) w i (U i) (U (i+1)))
    (hp : Packed (realOrder I) (U I.N) d bits) :
    SolvedIn I 1.898 (realOrder I) (parent I) bits := by
  rw [← Elementary.factor]
  exact solved hw h₀ hs (elementary_finish I) hp

theorem strong (ht : accepted = true)
    (hw : Allocation.Paid I (Selection.strongMode I) w)
    (h₀ : U 0 = Law.empty _)
    (hs : ∀ i < I.N, Step I Strong.g (strongGain I) w i (U i) (U (i+1)))
    (hp : Packed (realOrder I) (U I.N) d bits) :
    SolvedIn I (93333/50000) (realOrder I) (parent I) bits := by
  rw [← Strong.factor]
  exact solved hw h₀ hs (strong_finish I ht) hp

#print axioms elementary
#print axioms strong
end WTAP.Frontier.Trace
end
