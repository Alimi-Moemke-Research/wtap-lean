module

public import Uniform.Frontier.RealOptions
public import Uniform.Frontier.TableSpec

@[expose] public section


/-!
The Schedule.Table.Correct predicate and counter identities from
Time.ScheduleInput. Integer weights and all three counter values are
the corresponding geometric quantities multiplied by the grid scale.
-/
namespace WTAP.Time.Schedule.Table
open Finset Price
variable {L E : Type} {n : ℕ}

open Geometry

variable [Fintype E] [Fintype L] {D : Tree (Fin n) E} {A : Arms D L}
    {k : L → ℕ} {x : L → ℝ} {S : Table (Piece A k x) E n}

structure Correct {D : Tree (Fin n) E} (A : Arms D L) (k : L → ℕ) (x : L → ℝ)
    (S : Table (Piece A k x) E n) : Prop where
  weight : ∀ p, (S.D:ℝ) * Trim.size p = S.weight p
  stage : S.stage = (plan A k x).atTime
  seg : S.seg = (plan A k x).seg

variable [DecidableEq E] (hs : Correct A k x S)
include hs

theorem Correct.mass (e : E) (p : Piece A k x) :
    (S.mass e p : ℝ) = S.D * Trim.onEdge e p := by
  classical
  have he (j : Bool) : e ∈ S.seg p (true,j) ↔ A.w p.1 j e ≠ 0 ∧ Trim.retained e p := by
    rw [hs.seg]
    simp [plan,Geometry.seg,saved]
  rw [Table.mass,Trim.onEdge]
  by_cases h : Trim.retained e p
  · obtain ⟨j,hj⟩ := (mem_filter.mp (Trim.retained_on_path p h)).2
    have hh : e ∈ S.seg p (true,false) ∨ e ∈ S.seg p (true,true) := by
      cases j
      · exact Or.inl ((he _).mpr ⟨hj,h⟩)
      · exact Or.inr ((he _).mpr ⟨hj,h⟩)
    rw [ite_eq_left hh,ite_eq_left h,hs.weight]
  · have hh : ¬ (e ∈ S.seg p (true,false) ∨ e ∈ S.seg p (true,true)) := by
      simp only [he,h,and_false,or_self,not_false_eq_true]
    rw [ite_eq_right hh,ite_eq_right h,Nat.cast_zero,mul_zero]

theorem Correct.time (e : E) (p : Piece A k x) :
    S.time e p = Geometry.time A e p := by
  classical
  have he : e ∈ S.seg p (false,false) ↔ A.w p.1 false e ≠ 0 := by
    rw [hs.seg]
    simp [plan,Geometry.seg,fullArm]
  simp only [Table.time,he,hs.stage,plan,Geometry.stage,ite_true,Geometry.time]

theorem Correct.counters (h : Cut (Geometry.path A) x) (hk : Function.Injective k)
    (e : E) (i : Fin n) :
    let c := Geometry.counts A h hk e
    let s := S.counts e i
    (S.D:ℝ) * c.a i = s.a ∧ (S.D:ℝ) * c.d i = s.d ∧ (S.D:ℝ) * c.q i = s.q := by
  have hb (p : Piece A k x) : S.stage p (false,false) = A.birth p.1 := by rw [hs.stage]; rfl
  simp only [Geometry.counts,Trim.fromMass,Trim.atMass,Trim.beforeMass,Table.counts,mul_sum,
    Nat.cast_sum,hb,hs.time]
  refine ⟨sum_congr rfl ?_,sum_congr rfl ?_,sum_congr rfl ?_⟩
  all_goals
    intro p _
    split <;> simp [hs.mass]

#print axioms Correct.counters
end WTAP.Time.Schedule.Table
