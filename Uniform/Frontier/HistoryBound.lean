module

public import Uniform.Frontier.HistoryLoop
public import Uniform.Frontier.RepairLimit

@[expose] public section

/-!
The common denominator starts at one. Over the first n visits its bit
width grows by at most n times the charge fixed by the prepared input.
Together with the compressed support bound this discharges the size check.
-/
namespace WTAP.Frontier.History
open WTAP.Time Trimming

variable {I : Input} {z : Allocation.Prepared} {cost : Bill} {n : ℕ}
    {D : Trace.State I} {t : Compress.Table}

theorem fits (v : Codec.View (realOrder I) D t) (hn : n ≤ I.N)
    (hs : D.support.card ≤ 1 + Fintype.card (RealPiece I) + I.e)
    (hw : digits (Codec.common t.2) ≤ 1 + n * cost (context I.raw) z) :
    (Compress.tableEnc t).length ≤ limit cost (context I.raw,z) := by
  have he : edges (context I.raw).1 = I.e := edges_eq I
  have grid : OnGrid (Codec.common t.2) t.2 := by
    intro q hq
    refine ⟨Codec.numerator (Codec.common t.2) q,?_⟩
    rw [Int.cast_natCast]
    exact Codec.numerator_eq (v.positive q hq).le
      ((Codec.common_dvd _ _).mp (dvd_refl _) q hq)
  have bd := hw.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _)
  simp only [limit,Events.count_spec,he,ScheduleData.vertices_spec]
  refine Repair.table_bound v grid (Codec.common_pos _) ?_ (v.card.le.trans hs) le_rfl
  exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) bd)

theorem initial_width (x : Context) :
    digits (Codec.common (Trace.initial x).2) = 1 := by
  change digits (Codec.common [1]) = 1
  decide

theorem initial_size (I : Input) :
    (Law.empty (RealPiece I)).support.card ≤ 1 + Fintype.card (RealPiece I) + I.e := by
  obtain ⟨v⟩ := Trace.initial_spec I
  rw [← v.card]
  exact (Nat.le_add_right 1 _).trans (Nat.le_add_right _ _)

#print axioms fits
end WTAP.Frontier.History
