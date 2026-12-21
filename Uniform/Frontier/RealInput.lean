module

public import Uniform.Frontier.RealInputNumbers
public import Uniform.Frontier.RealRows
public import Uniform.Frontier.RealTable

@[expose] public section

/-!
A correct materialized table compiles to a system whose entries,
budgets, suffix requests and tolerance encode the mathematical schedule.
-/
namespace WTAP.Time.Schedule.Table
open Price Exec Geometry

variable {L E : Type} {n : ℕ} [Fintype E] [Fintype L]
    {D : Tree (Fin n) E} {A : Arms D L}
    {k : L → ℕ} {x : L → ℝ} {S : Table (Piece A k x) E n}

variable [DecidableEq E] (hs : Correct A k x S)
include hs

theorem Correct.compile (h : Cut (Geometry.path A) x) (hk : Function.Injective k)
    {m : Mode E} (hm : m.allowed D (Geometry.counts A h hk)) :
    (S.compile m).Encodes (plan A k x) Trim.size (Geometry.counts A h hk)
      m.μ m.k m.P := by
  refine ⟨hs.stage,hs.seg,?_,?_,?_⟩
  · intro p
    simp only [Table.compile,Nat.cast_mul,m.num_eq,← hs.weight,Nat.cast_ofNat]
    ring
  · intro e i
    obtain ⟨ha,hd,hq⟩ := hs.counters h hk e i
    simp only [Table.compile,Nat.cast_mul,m.request_eq hm S.D e i _ ha hd hq]
  · simp only [Table.compile,Nat.cast_mul,m.cap_eq]
    ring

#print axioms Correct.compile
end WTAP.Time.Schedule.Table
