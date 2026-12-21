module

public import Uniform.Frontier.HomSolve
public import Uniform.Frontier.CutLPRead
public import Uniform.Frontier.CutLPDecode
public import Uniform.Frontier.CutLPExist

@[expose] public section


/-!
A polynomial-time exact solver for nonnegative weighted set cover
relaxations. Input consists of the incidence rows and binary integer
costs. Failure means that some row has no covering column.
-/
namespace WTAP.Frontier.CutLP
open WTAP.Time Turing.MultiTapeTM ComputableInPolyTime

def solve (z : CostData) : Bool × List ℚ :=
  readSolution (z, Hom.answer (compile z))

theorem solve_time :
    ComputableInPolyTime solve costDataEnc (encProd encBool (encList encRat)) :=
  readSolution_time.comp (id'.prod (Hom.answer_time.comp compile_time))

theorem solve_spec {l e : ℕ} (P : Fin l → Finset (Fin e)) (C : Fin l → ℕ) :
    let a := solve (List.ofFn (fun j => List.ofFn fun i => decide (j ∈ P i)),List.ofFn C)
    (∃ r : Fin l → ℚ, a = (true,List.ofFn r) ∧ Cut P (fun i => (r i : ℝ)) ∧
      ∀ z, Cut P z → (∑ i, (C i : ℝ) * (r i : ℝ)) ≤ ∑ i, (C i : ℝ) * z i) ∨
    (a = (false,[]) ∧ ¬ ∀ j, ∃ i, j ∈ P i) := by
  obtain ⟨hn,hc⟩ := cols_enum l e
  obtain ⟨hr,hd⟩ := rows_enum l e
  simp only [solve, compile_spec]
  rcases Hom.answer_spec _ _ (coeff P C) hn hc hr hd with ⟨q,hq,hnorm⟩ | ⟨ha,hno⟩
  · rw [hq,readSolution_true _ q (List.length_ofFn (f := C))]
    exact Or.inl ⟨_,rfl,decode q hnorm⟩
  · rw [ha,readSolution_false]
    exact Or.inr ⟨rfl,fun hf => hno ((Hom.normal_iff _).mpr (exists_witness P C hf))⟩

#print axioms solve_time
#print axioms solve_spec
end WTAP.Frontier.CutLP
