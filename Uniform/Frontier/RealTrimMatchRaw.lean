module

public import Uniform.Frontier.RealTrimMatch
public import Uniform.Frontier.RealTrimMatchOrder

@[expose] public section


/-!
The geometric interpretation of the table emitted by the polynomial
preprocessor. All witnesses come from the input, including the link
ranking and the order in which the portions were emitted.
-/
noncomputable section
namespace WTAP.Frontier.Trimming
open WTAP.Time Raw

variable (I : Input)

theorem realTable_correct :
    Schedule.Table.Correct (realArms I) (trimData I).key (fun l => (I.r l : ℝ))
      (realTable I) :=
  TrimData.table_correct_of_match (A := realArms I) (T := trimData I)
    (realFits I).1 (realOnArm I) (realCut I) (realLabel I) (realLabel_spec I)

theorem realSlot (p : RealPiece I) (c : Price.Choice) :
    slot I (realLabel I p) c =
      ((Geometry.stage (realArms I) p c).val,
        mask (outLab I.e) (Geometry.seg (realArms I) p c)) := by
  change (((realTable I).stage p c).val,mask (outLab I.e) ((realTable I).seg p c)) = _
  rw [(realTable_correct I).stage,(realTable_correct I).seg]
  rfl

theorem realRow (p : RealPiece I) :
    let q := realLabel I p
    let r := entry I q
    r.1.1 = p.1.val ∧
    ((trimData I).d : ℝ) * p.2.val = r.1.2 ∧
    ((trimData I).d : ℝ) * Trim.size p = r.2.1 :=
  ⟨congrArg Fin.val (realLabel_spec I p).1,(realLabel_spec I p).2,
    (realTable_correct I).weight p⟩

def realCounts := Geometry.counts (realArms I) (realCut I) (key_injective I)

theorem realCounts_spec (e : Fin I.e) (i : Fin I.N) :
    let z := materialize I.raw
    let t := ScheduleData.counts z.2 e.val i.val
    let c := realCounts I e
    (z.1 : ℝ) * c.a i = t.1 ∧ (z.1 : ℝ) * c.d i = t.2.1 ∧ (z.1 : ℝ) * c.q i = t.2.2 := by
  dsimp only
  rw [realCounters,realRows]
  exact (realTable_correct I).counters (realCut I) (key_injective I) e i

theorem realParent_total (l : Fin I.l) :
    (∑ p : RealPiece I, if p.1 = l then Trim.size p else 0) = (I.r l : ℝ) :=
  Trim.sum_parent (realCut I) (trimData I).key l

#print axioms realTable_correct
#print axioms realSlot
#print axioms realRow
#print axioms realCounts_spec
#print axioms realParent_total
end WTAP.Frontier.Trimming
end
