module

public import Uniform.Frontier.Linear
public meta import Uniform.Frontier.Linear

@[expose] public section

/-!
Recover the unique real solution of the equalities as rationals in the
original column order. Uniqueness is needed only for identifying the output.
-/
namespace WTAP.Frontier.Linear
open WTAP.Time WTAP.BinarySystem Cslib.LinearAlgebra Finset

variable {I J : Type} (cols : List I) (rows : List J) (A : Schedule.System I J)

private def table : LinearSystemInput :=
  ⟨⟨rows.length,cols.length,rows.map fun j =>
    cols.map fun i => if A.entry i j then (A.den : ℚ) else 0⟩,
    rows.map fun j => (A.rhs j : ℚ)⟩

private theorem system_eq : system (Decision.encode cols rows A) = table cols rows A := by
  simp only [system,Decision.encode,table,List.length_map,List.map_map,Function.comp_def]

private theorem entry (j : Fin rows.length) (i : Fin cols.length) :
    (table cols rows A).matrix.toMatrix j i =
      if A.entry (cols.get i) (rows.get j) then (A.den : ℚ) else 0 := by
  change ((rows.map fun j => cols.map fun i =>
    if A.entry i j then (A.den : ℚ) else 0).getD j.val []).getD i.val 0 = _
  rw [List.getD_eq_getElem _ [] (by simp),List.getElem_map,
      List.getD_eq_getElem _ _ (by simp),List.getElem_map]
  rfl

private theorem rhs (j : Fin rows.length) :
    (table cols rows A).rhs.getD j.val 0 = (A.rhs (rows.get j) : ℚ) := by
  simp only [table]
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_map]
  rfl

variable [Fintype I]

private theorem equations (hn : cols.Nodup) (hc : ∀ i, i ∈ cols)
    (hr : rows.Nodup) (hd : ∀ j, j ∈ rows) (v : I → ℝ) :
    (∀ j : Fin rows.length, ∑ i : Fin cols.length,
      ((table cols rows A).matrix.toMatrix j i : ℝ) * v (cols.get i) =
      ((table cols rows A).rhs.getD j.val 0 : ℝ)) ↔
    (∀ j, (A.den : ℝ) * total A.mat v j = A.rhs j) := by
  classical
  rw [← (Decision.enumeration rows hr hd).forall_congr_right]
  apply forall_congr'
  intro j
  rw [rhs,Rat.cast_natCast,total,← (Decision.enumeration cols hn hc).sum_comp, mul_sum]
  apply Eq.congr_left
  apply sum_congr rfl
  intro i _
  rw [entry]
  change ((if A.entry (cols.get i) (rows.get j) then (A.den : ℚ) else 0 : ℚ) : ℝ) *
    v (cols.get i) = (A.den : ℝ) * (if A.mat (cols.get i) (rows.get j) then v (cols.get i) else 0)
  unfold Schedule.System.mat
  cases A.entry (cols.get i) (rows.get j) <;> simp

theorem run_spec (hn : cols.Nodup) (hc : ∀ i, i ∈ cols)
    (hr : rows.Nodup) (hd : ∀ j, j ∈ rows)
    (x : I → ℝ) (hx : A.feasible x)
    (hu : ∀ y : I → ℝ, (∀ j, (A.den : ℝ) * total A.mat y j = A.rhs j) → y = x) :
    ∃ q : I → ℚ, run (Decision.encode cols rows A) = cols.map q ∧ Schedule.System.cast q = x := by
  rw [run,system_eq]
  let e := Decision.enumeration cols hn hc
  let w := output (table cols rows A)
  obtain ⟨hlen,hw⟩ := output_spec (table cols rows A) (fun i => x (cols.get i))
    ((equations cols rows A hn hc hr hd x).mpr hx.2)
  change w.length = cols.length at hlen
  let q := fun i => w.getD (e.symm i).val 0
  have hq (i : Fin cols.length) : q (cols.get i) = w.getD i.val 0 := by
    change w.getD (e.symm (e i)).val 0 = _
    rw [e.symm_apply_apply]
  refine ⟨q,?_,hu _ ((equations cols rows A hn hc hr hd _).mp ?_)⟩
  · apply List.ext_getElem (show w.length = (cols.map q).length by rw [List.length_map, hlen])
    intro i hi hj
    rw [List.getElem_map]
    change w[i] = q (cols.get ⟨i,by omega⟩)
    rw [hq,List.getD_eq_getElem _ _ hi]
  · intro j
    simp only [Schedule.System.cast,hq]
    exact hw j

-- A redundant row, a deleted coordinate, a nonintegral solution and empty dimensions.
#guard run (2, 5, [3,0,3], [[true,true],[false,true],[true,true]]) = [3/5,0]
#guard run (2, 3, [1,3], [[false,true],[true,true]]) = [2/3,1/3]
#guard run (0, 1, [0], [[]]) = []
#guard run (0, 1, [], []) = []

#print axioms run_spec
end WTAP.Frontier.Linear
