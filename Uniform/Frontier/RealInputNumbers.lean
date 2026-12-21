module

public import Uniform.Frontier.RealInputMode
public import Uniform.Frontier.RealBranch
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
Exact scaling of the real schedule requests. The bonus table uses
signed differences at the knots, including at the final interval.
-/
namespace WTAP.Time.Schedule.Mode
open Finset Price
variable {E : Type} {n : ℕ}

theorem clip_eq (D q j : ℕ) (x : ℝ) (hx : (D:ℝ) * x = q) :
    (clip D q j : ℝ) = D * Cert.clip 1 (32*x-j) := by
  have cut (a b : ℕ) : ((a-b : ℕ):ℝ) = max ((a:ℝ)-b) 0 := by
    rcases le_total b a with h|h
    · rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]
  rw [clip,Cert.clip,Nat.cast_min,cut, mul_min_of_nonneg _ _ (Nat.cast_nonneg D),
    mul_max_of_nonneg _ _ (Nat.cast_nonneg D),mul_zero,mul_one,max_comm (0:ℝ)]
  push_cast
  rw [← hx]
  congr 2
  ring

theorem bonus_eq (t : Branch.Row) (D q : ℕ) (x : ℝ) (hx : (D:ℝ) * x = q) :
    (bonus t D q : ℝ) = 1000000 * D * Branch.P t x := by
  unfold bonus Branch.P Cert.bonus
  rw [Int.cast_add,Int.cast_mul,Int.cast_sum,mul_add,mul_sum]
  congr 1
  · rw [Branch.p]
    push_cast
    ring
  · refine sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,
      clip_eq D q j x hx,Branch.p,Branch.p]
    ring

variable (m : Mode E)

theorem denom_le : m.denom ≤ 2^20 := by cases m <;> norm_num [denom]
theorem num_eq : (m.num:ℝ) = m.denom * m.μ := by cases m <;> norm_num [num,denom,μ,Strong.μ]
theorem cap_eq : (m.cap:ℝ) = m.denom * m.k := by cases m <;> norm_num [cap,denom,k,Strong.k]
theorem μ_le : m.μ ≤ 1 := by cases m <;> norm_num [μ,Strong.μ]
theorem k_le : m.k ≤ 1 := by cases m <;> norm_num [k,Strong.k]

variable [Fintype E] {D : Tree (Fin n) E} {c : E → Counts n}

theorem reward_eq (hm : allowed D c m) (d : ℕ) (e : E) (i : Fin n) (q : ℕ)
    (hq : (d:ℝ) * (c e).q i = q) :
    (m.reward d e i q : ℝ) = m.denom * (d:ℝ) * m.P e i ((c e).q i) := by
  cases m with
  | elementary =>
    simp only [reward,denom,P,Nat.cast_mul]
    rw [← hq]
    norm_num
    ring
  | strong t =>
    have hp := Branch.P_nonneg (t e i) _ ((c e).qn i i.isLt) (Rows.domain hm e i)
    have hpos : (0:ℝ) ≤ (bonus (t e i) d q : ℝ) := by
      rw [bonus_eq _ _ _ _ hq]
      positivity
    simp only [reward,denom,P]
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by exact_mod_cast hpos),bonus_eq _ _ _ _ hq]
    norm_num

theorem request_eq (hm : allowed D c m) (d : ℕ) (e : E) (i : Fin n) (s : Counters)
    (ha : (d:ℝ) * (c e).a i = s.a) (hd : (d:ℝ) * (c e).d i = s.d)
    (hq : (d:ℝ) * (c e).q i = s.q) :
    (m.request d e i s:ℝ) = m.denom * (d:ℝ) * (c e).request m.μ (m.P e) i := by
  rw [request,Nat.cast_add,Nat.cast_mul,Nat.cast_min,Nat.cast_mul,m.num_eq,← ha,← hd,
    m.reward_eq hm d e i _ hq,Counts.request,mul_add,
    mul_min_of_nonneg _ _ (by positivity)]
  congr 1
  · ring
  · congr 1
    ring

#print axioms request_eq
end WTAP.Time.Schedule.Mode
