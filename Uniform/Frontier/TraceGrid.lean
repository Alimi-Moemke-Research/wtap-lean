module

public import Uniform.Frontier.TraceCompression
public import Uniform.Frontier.PackedGrid
public import Uniform.Frontier.Cleared

@[expose] public section

/-!
A visit starts on the product of the fixed allocation grid and the
incoming law grid. The support reduction then needs only an additional
factor controlled by the number of statistics and the input support.
-/
namespace WTAP.Frontier.Trace
open WTAP.Time Trimming

def FactorBound (c e : ℕ) : Prop :=
  ∀ {B n d : ℕ} {u w : List ℚ}, OnGrid d u → Chain B u n w →
    ∃ k : ℕ, 0 < k ∧ k ≤ 2 ^ (n * (c * (B+1)^e)) ∧ OnGrid (d*k) w

theorem factors : ∃ c e, FactorBound c e := Codec.factor_bound

theorem digits_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    digits (a*b) ≤ digits a + digits b := by
  apply (Nat.log2_lt (Nat.mul_pos ha hb).ne').mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le Nat.lt_log2_self Nat.lt_log2_self.le
    (by exact hb.trans_le Nat.lt_log2_self.le)

theorem grid_of_dvd {xs : List ℚ} {d : ℕ} (h : ∀ q ∈ xs, q.den ∣ d) : OnGrid d xs := by
  intro q hq
  obtain ⟨k,rfl⟩ := h q hq
  refine ⟨q.num * k,?_⟩
  rw [Nat.cast_mul,mul_right_comm,mul_comm _ q,Rat.mul_den_eq_num,
    Int.cast_mul,Int.cast_natCast]

theorem allocation_grid {I : Input} {m : Schedule.Mode (Fin I.e)} {z : Allocation.Prepared}
    (hz : Allocation.Cleared I m z) {d : ℕ} (hd : z.1 ∣ d) : OnGrid d z.2 := by
  obtain ⟨q,he,_,h⟩ := hz.allocation
  apply grid_of_dvd
  rw [he]
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  exact (h j).trans hd

theorem budget_mono (d : ℕ) {n m : ℕ} (h : n ≤ m) :
    Compress.budget d n ≤ Compress.budget d m := by
  unfold Compress.budget
  gcongr

theorem extra_mono (c e l r : ℕ) {n m : ℕ} (h : n ≤ m) :
    Codec.extraBits c e l r n ≤ Codec.extraBits c e l r m := by
  unfold Codec.extraBits
  exact Nat.mul_le_mul h (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ (budget_mono _ h)) _))

theorem compress_width {c e : ℕ} (factor : FactorBound c e)
    {I : Input} {D : State I} {t : Compress.Table} (v : Codec.View (realOrder I) D t)
    {d n : ℕ} (hd : 0 < d) (hg : OnGrid d t.2) (hn : t.1.length ≤ n) :
    digits (Codec.common (compress (context I.raw) t).2) ≤
      digits d + Codec.extraBits c e (Fintype.card (RealPiece I)) I.e n := by
  let l := Fintype.card (RealPiece I)
  let rs := Codec.rows (realOrder I) (path I) (outLab I.e)
  let u := Masks.add rs t
  have len : u.1.length = t.1.length := by simp [u,Masks.add]
  have hw : u.2.length = t.1.length := v.valid.dim
  have g : OnGrid d u.2 := hg
  obtain ⟨s,ch⟩ := (Compress.run (l+rs.length) u (Masks.valid_add v.valid rs) u.1.length).chain
  obtain ⟨k,hk,hb,hg'⟩ := factor g ch
  have extra : k ≤ 2 ^ Codec.extraBits c e l I.e n := by
    have hs := (Nat.le_add_left _ _).trans ch.length
    rw [hw] at hs
    have hr : rs.length = I.e := by simp [rs,Codec.rows]
    rw [len,hr] at hb
    refine hb.trans (Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_right _ hs).trans (extra_mono c e l I.e hn)))
  have div : Codec.common (compress (context I.raw) t).2 ∣ d*k := by
    rw [compress,Events.count_spec,Events.paths_spec,
      Codec.checkedReduce_eq v.valid (Codec.rows_sized _ _ _) v.width]
    exact Codec.common_min (Nat.mul_pos hd hk) hg'
  apply (Nat.log2_lt (Codec.common_pos _).ne').mpr
  rw [pow_add]
  exact (Nat.le_of_dvd (Nat.mul_pos hd hk) div).trans_lt
    (Nat.mul_lt_mul_of_lt_of_le Nat.lt_log2_self extra (hk.trans_le extra))

#print axioms compress_width
end WTAP.Frontier.Trace
