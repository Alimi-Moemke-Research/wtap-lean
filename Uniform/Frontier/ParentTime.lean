module

public import Uniform.Frontier.Parent

@[expose] public section


/-!
Cost of bounded parent iteration. At most the length of the edge list
is added to the unary address size per step, even for malformed tables.
-/
namespace WTAP.Frontier.Selection
open WTAP.Time ScheduleData Trimming Turing.MultiTapeTM ComputableInPolyTime

variable {γ : Type} {src : γ ↪ Tape} {v e : γ → ℕ} {x : γ → Context}
variable (hx : ComputableInPolyTime x src contextEnc) (hv : ComputableInPolyTime v src encUnary)
    (he : ComputableInPolyTime e src encUnary)

include hx
include he in
theorem arc_time : ComputableInPolyTime
    (fun z => (x z).1.1.2.1.getD (e z) (0,0)) src Raw.rankedEnc :=
  listGetDWithInput hx.fst'.fst'.snd'.fst' he (0,0)

include he
theorem up_time : ComputableInPolyTime (fun z => up (x z) (e z)) src encUnary := by
  have p := fst src encUnary
  have t := (arc_time (hx.comp p) (snd _ _)).snd'
  have s := (arc_time hx he).fst'.comp p
  exact first_time (f := fun z i => decide (dest (x z) i = source (x z).1 (e z)))
    (edges_time hx.fst') he (t.decide_eq' s)

include hv
theorem step_time : ComputableInPolyTime (fun z => step (x z) (v z) (e z)) src encUnary :=
  ((arc_time hx he).fst'.decide_eq' hv).ite he (up_time hx he)

theorem walk_time {k : γ → ℕ} (hk : ComputableInPolyTime k src encUnary) :
    ComputableInPolyTime (fun z => (step (x z) (v z))^[k z] (e z)) src encUnary := by
  have p := fst (encProd contextEnc encUnary) encUnary
  have h := step_time p.fst' p.snd' (snd _ _)
  refine iterateWith_of_bounded_growth (step := fun z : Context × ℕ => step z.1 z.2)
    (hx.prod hv) hk he h (edges_time hx.fst').polyBounded_length ?_
  intro z a
  simp only [encUnary_apply,List.length_replicate]
  exact step_bound _ _ _

#print axioms walk_time
end WTAP.Frontier.Selection
