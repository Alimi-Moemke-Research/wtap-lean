module

public import Uniform.Frontier.DecisionMatrix
public import Uniform.Frontier.DecisionBudget
public import Uniform.Frontier.Alternative
public import Uniform.Frontier.Outer
public import Uniform.Frontier.Recovery

@[expose] public section

/-!
A uniform binary LP solver. Test the homogeneous alternative, then
prune columns and solve the remaining equations over the rationals.
Both procedures run on the explicit input, including its dimensions.
-/
namespace WTAP.Frontier.Decision
open WTAP.Time Turing.MultiTapeTM ComputableInPolyTime

def test : Data → Bool := Bool.not ∘ ((fun p : Cslib.LinearAlgebra.RatTable × ℕ =>
  Outer.run p.1 p.2) ∘ fun z => (matrix z,budget z))

def solve := recover test

theorem test_time : ComputableInPolyTime test dataEnc encBool :=
  bool_not.comp (Outer.run_time.comp (matrix_time.prod budget_time))

theorem test_spec : Decides test := by
  intro I J _ _ cols rows A hc mc hr mr
  obtain ⟨e,f,hm⟩ := matrix_spec cols rows A hc mc hr mr
  obtain ⟨B,hsize,hb⟩ := budget_spec cols rows A hc mc hr mr
  have hs : Rescale.strict (Alternative.matrix A) ↔ ¬ ∃ x, A.feasible x :=
    ⟨fun ⟨v,hv⟩ => Alternative.infeasible A v hv, Alternative.qualitative A⟩
  let : NeZero (matrix (encode cols rows A)).numRows := ⟨Nat.succ_ne_zero _⟩
  have hit := Outer.run_iff_strict_of_equiv (matrix (encode cols rows A))
    (Alternative.matrix A) e f hm (Alternative.budget I J B)
    (fun h => Alternative.bounded A hsize (hs.mp h))
  rw [test,Function.comp_apply,Function.comp_apply,hb,Bool.not_eq_true',← Bool.not_eq_true,hit,hs,not_not]

theorem solve_time : ComputableInPolyTime solve dataEnc (encList encRat) :=
  recover_time test_time

theorem solve_spec : Solves solve := recover_spec test_spec

/-- Return an explicit infeasibility indicator, without requiring the
caller to promise a feasible input. -/
def answer (z : Data) : Bool × List ℚ :=
  if test z then (true,solve z) else (false,[])

theorem answer_time : ComputableInPolyTime answer dataEnc (encProd encBool (encList encRat)) :=
  test_time.ite ((const true).prod solve_time) (const (false,[]))

theorem answer_spec {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (cols : List I) (rows : List J) (A : Schedule.System I J)
    (hc : cols.Nodup) (mc : ∀ i, i ∈ cols) (hr : rows.Nodup) (mr : ∀ j, j ∈ rows) :
    let out := answer (encode cols rows A)
    (out = (false,[]) ∧ ¬ ∃ x, A.feasible x) ∨
      ∃ q, out = (true,cols.map q) ∧ A.feasible (Schedule.System.cast q) ∧
        BinarySystem.Rigid A.mat (Schedule.System.cast q) := by
  have ht := test_spec cols rows A hc mc hr mr
  dsimp only [answer]
  split
  · next h =>
      obtain ⟨q,hq,hf,hu⟩ := solve_spec cols rows A hc mc hr mr (ht.mp h)
      exact Or.inr ⟨q,congrArg (fun xs => (true,xs)) hq,hf,hu⟩
  · next h => exact Or.inl ⟨rfl,mt ht.mpr h⟩

#print axioms test_spec
#print axioms answer_time
#print axioms answer_spec
end WTAP.Frontier.Decision
