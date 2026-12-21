module

public import Uniform.Frontier.Parent
public import Uniform.Frontier.Fork

@[expose] public section


/-!
The recursive schedule rule inspects at most n sources. An iterative
walk performs n−1 moves and inspects the final source. It stops moving
when the target is found or the current edge has no parent.
-/
namespace WTAP.Frontier.Selection
open WTAP.Time ScheduleData Trimming Schedule.Choice

def fallback := Branch.table (.heavy 15)

def resolve (x : Context) (v e : ℕ) :=
  if decide (source x.1 e = v) then fork x v e else fallback

def route (x : Context) (v e : ℕ) :=
  resolve x v ((step x v)^[vertices x - 1] e)

variable (I : Input) (v : Raw.Vertices I) (e : Fin I.e)

theorem found (h : (Raw.tree I).src e = v) :
    resolve (context I.raw) v.val e.val =
      Branch.table (((table I).fork (Raw.tree I) (List.finRange I.e) v).1 e) := by
  have hs : source (context I.raw).1 e.val = v.val := (source_eq I e).trans (congrArg Fin.val h)
  simp only [resolve,hs,decide_true,ite_true,fork_spec]

theorem missed (h : (Raw.tree I).src e ≠ v) :
    resolve (context I.raw) v.val e.val = fallback := by
  have hs : source (context I.raw).1 e.val = ((Raw.tree I).src e).val := source_eq I e
  have hn := mt Fin.ext h
  simp [resolve,hs,hn]

theorem walk_spec (k : ℕ) :
    resolve (context I.raw) v.val ((step (context I.raw) v.val)^[k] e.val) =
      Branch.table (follow (Raw.tree I) (List.finRange I.e) v
        ((table I).fork (Raw.tree I) (List.finRange I.e) v).1 (k+1) e).1 := by
  induction k generalizing e with
  | zero =>
    rw [Function.iterate_zero_apply,follow]
    by_cases h : (Raw.tree I).src e = v
    · rw [ite_eq_left h]
      exact found I v e h
    · rw [ite_eq_right h,missed I v e h]
      cases hp : (Schedule.Choice.parent (Raw.tree I) (List.finRange I.e) e).1 <;> simp only [hp] <;> rfl
  | succ k ih =>
    rw [follow]
    by_cases h : (Raw.tree I).src e = v
    · have hfix : step (context I.raw) v.val e.val = e.val := by rw [step_eq,ite_eq_left h]
      rw [Function.iterate_fixed hfix,ite_eq_left h]
      exact found I v e h
    · rw [ite_eq_right h]
      have ht := step_eq I e v
      rw [ite_eq_right h] at ht
      cases hp : (Schedule.Choice.parent (Raw.tree I) (List.finRange I.e) e).1 with
      | none =>
        rw [hp] at ht
        have hfix : step (context I.raw) v.val e.val = e.val := ht
        rw [Function.iterate_fixed hfix,missed I v e h]
        simp only [hp]
        rfl
      | some j =>
        rw [hp] at ht
        rw [Function.iterate_succ_apply,ht]
        simp only [hp]
        exact ih j

theorem route_spec : route (context I.raw) v.val e.val =
    Branch.table ((table I).rows (Raw.tree I) (List.finRange I.e) e v.val) := by
  have pos : 0 < I.N := Nat.zero_lt_of_lt v.isLt
  have h := walk_spec I v e (I.N-1)
  rw [Nat.sub_add_cancel pos] at h
  rw [route,vertices_spec]
  unfold Schedule.Table.rows
  rw [dite_eq_left (show v.val < I.N from v.isLt)]
  exact h

#print axioms route_spec
end WTAP.Frontier.Selection
