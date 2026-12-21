module

public import Uniform.Frontier.Route
public import Uniform.Frontier.ForkTime

@[expose] public section


/-!
Select every bonus curve from the computed tables. Combining selection
and compilation gives the entire strong-mode binary system from raw bits,
without an extra parameter. LP feasibility and recovery are separate.
-/
namespace WTAP.Frontier.Selection
open WTAP.Time ScheduleData Trimming Turing.MultiTapeTM ComputableInPolyTime

def select (x : Context) : Pricing :=
  (true,(List.range (edges x.1)).map fun e =>
    (List.range (vertices x)).map fun v => route x v e)

def strongLP := selectedLP select

theorem route_time {γ : Type} {src : γ ↪ Tape} {v e : γ → ℕ} {x : γ → Context}
    (hx : ComputableInPolyTime x src contextEnc) (hv : ComputableInPolyTime v src encUnary)
    (he : ComputableInPolyTime e src encUnary) :
    ComputableInPolyTime (fun z => route (x z) (v z) (e z)) src curveEnc := by
  have n := unary_sub.comp ((vertices_time.comp hx).prod (const 1))
  have a := walk_time hx hv he n
  exact ((arc_time hx a).fst'.decide_eq' hv).ite (fork_time hx hv a) (const fallback)

theorem select_time : ComputableInPolyTime select contextEnc pricingEnc := by
  have p := fst contextEnc encUnary
  have q := fst (encProd contextEnc encUnary) encUnary
  have e := snd contextEnc encUnary
  have t := route_time (p.comp q) (snd _ _) (e.comp q)
  have f := listTabulate (g := fun w : Context × ℕ => fun v => route w.1 v w.2)
    (vertices_time.comp p) t
  exact (const true).prod (listTabulate (g := fun x : Context => fun e =>
    (List.range (vertices x)).map fun v => route x v e)
    (edges_time (id' (encIn := contextEnc)).fst') f)

theorem strongLP_time : ComputableInPolyTime strongLP encBits systemEnc :=
  selectedLP_time select_time

variable (I : Input)

noncomputable def strongMode : Schedule.Mode (Fin I.e) :=
  .strong ((table I).rows (Raw.tree I) (List.finRange I.e))

theorem select_spec : select (context I.raw) = pricing I (strongMode I) := by
  rw [select,size,vertices_spec,strongMode,pricing]
  refine Prod.ext rfl ?_
  apply Codec.tabulate
  intro e
  apply Codec.tabulate
  intro v
  exact route_spec I v e

theorem strongLP_spec [DecidableEq (Piece I)] :
    strongLP I.raw = serializeSystem I ((table I).compile (strongMode I)).system :=
  selectedLP_spec I (strongMode I) (select_spec I)

#print axioms select_spec
#print axioms strongLP_time
#print axioms strongLP_spec
end WTAP.Frontier.Selection
