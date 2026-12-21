module

public import Uniform.Frontier.Decision
public import Uniform.Frontier.RealInput
public import Uniform.Frontier.RealQuery
public import Uniform.Frontier.RealChoiceInput
public import Uniform.Frontier.RealSchedulesPaid

@[expose] public section

/-!
From a WTAP bit string to the four weights per piece. The order of real
portions is induced by the emitted integer table. In particular neither
feasibility, a support, a row profile nor an LP solver is a machine input.
-/
namespace WTAP.Frontier.Allocation
open WTAP.Time ScheduleData Trimming Turing.MultiTapeTM

def run := ScheduleQuery.run Decision.solve
def elementary := ScheduleQuery.solveElementary Decision.solve
def strong := ScheduleQuery.solveStrong Decision.solve

theorem run_time {select : Context → Pricing}
    (h : ComputableInPolyTime select contextEnc pricingEnc) :
    ComputableInPolyTime (run select) contextEnc (encList encRat) :=
  ScheduleQuery.run_time Decision.solve_time h

theorem elementary_time : ComputableInPolyTime elementary encBits (encList encRat) :=
  ScheduleQuery.solveElementary_time Decision.solve_time

theorem strong_time : ComputableInPolyTime strong encBits (encList encRat) :=
  ScheduleQuery.solveStrong_time Decision.solve_time

variable (I : Input)

noncomputable abbrev arms := Geometry.arms (Raw.realArms I) (Raw.trimData I).key
  (fun l => (I.r l : ℝ))

def Paid (m : Schedule.Mode (Fin I.e)) (w : RealPiece I → Price.Choice → ℚ) : Prop :=
  Price.Paid (arms I) Trim.size (realCounts I) m.μ m.k m.P (fun p c => (w p c : ℝ))

def Result (m : Schedule.Mode (Fin I.e)) (xs : List ℚ) : Prop :=
  ∃ q : RealQuery.Column I → ℚ, xs = (RealQuery.columns I).map q ∧
    Paid I m (fun p c => q (.inl (p,c)))

theorem solved {solve : Decision.Data → List ℚ} (hs : Decision.Solves solve)
    (m : Schedule.Mode (Fin I.e)) {select : Context → Pricing}
    (h : select (context I.raw) = pricing I m) (hm : m.allowed (Raw.tree I) (realCounts I)) :
    Result I m (ScheduleQuery.run solve select (context I.raw)) := by
  classical
  have enc := (realTable_correct I).compile (Raw.realCut I) (Raw.key_injective I) hm
  obtain ⟨w,hw⟩ := Schedule.Mode.paid (Raw.realCut I) (Raw.key_injective I)
    (Raw.realOrdered I) hm
  obtain ⟨q,hq,hsol,_⟩ := hs (RealQuery.columns I) (RealQuery.rows I)
    ((realTable I).compile m).system
    (RealQuery.columns_enum I).1 (RealQuery.columns_enum I).2
    (RealQuery.rows_enum I).1 (RealQuery.rows_enum I).2 ⟨_,enc.feasible hw⟩
  exact ⟨q,(congrArg solve (RealQuery.selected_spec I m h)).trans hq,enc.decode hw hsol⟩

theorem run_spec (m : Schedule.Mode (Fin I.e)) {select : Context → Pricing}
    (h : select (context I.raw) = pricing I m) (hm : m.allowed (Raw.tree I) (realCounts I)) :
    Result I m (run select (context I.raw)) :=
  solved I Decision.solve_spec m h hm

theorem elementary_spec : Result I .elementary (elementary I.raw) :=
  solved I Decision.solve_spec .elementary (select := fun _ => (false,[])) rfl trivial

theorem strong_spec : Result I (Selection.strongMode I) (strong I.raw) :=
  solved I Decision.solve_spec (Selection.strongMode I) (Selection.select_spec I) (Selection.strong_allowed I)

#print axioms elementary_time
#print axioms elementary_spec
#print axioms strong_time
#print axioms strong_spec
end WTAP.Frontier.Allocation
