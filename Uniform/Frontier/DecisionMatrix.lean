module

public import Uniform.Frontier.DecisionInput
public import Uniform.Frontier.ProjectionTime

@[expose] public section

/-!
Serialize the signed alternative with the negative right side first.
A spare coordinate makes an all-zero variable column strictly positive.
It leaves the equations of the original feasibility problem unchanged.
-/
namespace WTAP.Frontier.Decision
open WTAP.Time Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.LinearAlgebra.RatTable

def block (bits : Tape) : List ℚ :=
  (if bits.any id then 0 else 1) :: bits.map (fun b => if b then 1 else 0)

def matrix (z : Data) : RatTable :=
  ⟨z.1 + 1, z.2.2.1.length + 1, (0 :: z.2.2.1.map (fun v : ℕ => -(v : ℚ))) ::
    (List.range z.1).map fun i => block (z.2.2.2.map fun t => t.getD i false)⟩

theorem block_time : ComputableInPolyTime block (encList encBool) (encList encRat) := by
  polytime [block]

theorem matrix_time : ComputableInPolyTime matrix dataEnc RatTable.enc := by
  have h := block_time
  unfold dataEnc ScheduleData.systemEnc Compress.keysEnc Compress.keyEnc
  polytime [matrix]

variable {I J : Type} (cols : List I) (rows : List J) (A : Schedule.System I J)

noncomputable def plusOne {X : Type} (xs : List X) (hn : xs.Nodup) (hc : ∀ i, i ∈ xs) :
    Fin (xs.length + 1) ≃ Option X :=
  (finSuccEquiv _).trans (Equiv.optionCongr (enumeration xs hn hc))

theorem get_col (i : Fin cols.length) :
    (rows.map (fun j => cols.map (fun k => A.entry k j))).map (fun t => t.getD i.val false) =
    rows.map (A.entry (cols.get i)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  simp

theorem matrix_spec [Fintype J] (hc : cols.Nodup) (mc : ∀ i, i ∈ cols)
    (hr : rows.Nodup) (mr : ∀ j, j ∈ rows) :
    ∃ (e : Fin (matrix (encode cols rows A)).numRows ≃ Option I)
      (f : Fin (matrix (encode cols rows A)).numCols ≃ Option J), ∀ i j,
      (matrix (encode cols rows A)).toMatrix i j = (Alternative.matrix A (e i) (f j) : ℚ) := by
  let raw := (matrix (encode cols rows A)).rows
  change ∃ (e : Fin (cols.length + 1) ≃ Option I)
      (f : Fin ((rows.map A.rhs).length + 1) ≃ Option J), ∀ i j,
      (raw.getD i.val []).getD j.val 0 = (Alternative.matrix A (e i) (f j) : ℚ)
  rw [List.length_map]
  dsimp only [raw, matrix, encode]
  refine ⟨plusOne cols hc mc,plusOne rows hr mr,?_⟩
  intro i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [Fin.val_zero,Fin.val_succ,List.getD_cons_zero,List.getD_cons_succ]
      rw [List.getD_eq_getElem _ _ (by simp),List.getElem_map,List.getElem_map]
      simp [plusOne,Alternative.matrix,enumeration]
      rfl
  | succ i =>
    rw [Fin.val_succ,List.getD_cons_succ,Projection.read_map,get_col]
    induction j using Fin.cases with
    | zero =>
      have hz : (rows.map (A.entry (cols.get i))).any id = false ↔
          ∀ j, A.entry (cols.get i) j = false := by
        simp [List.any_eq_false,mr]
      change (if (rows.map (A.entry (cols.get i))).any id then (0 : ℚ) else 1) =
        ((if ∀ j, A.entry (cols.get i) j = false then 1 else 0 : ℤ) : ℚ)
      by_cases h : (rows.map (A.entry (cols.get i))).any id = false
      · rw [h,ite_eq_left (hz.mp h)]
        simp
      · rw [Bool.eq_true_of_not_eq_false h,ite_eq_right (mt hz.mpr h)]
        simp
    | succ j =>
      simp only [block,Fin.val_succ,List.getD_cons_succ]
      rw [List.getD_eq_getElem _ _ (by simp),List.getElem_map,List.getElem_map]
      simp [plusOne,Alternative.matrix,enumeration]
      rfl

#print axioms matrix_time
#print axioms matrix_spec
end WTAP.Frontier.Decision
