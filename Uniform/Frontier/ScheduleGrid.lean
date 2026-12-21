module

public import Uniform.Frontier.RealTrimBase
public import Uniform.Frontier.EncodeTime

@[expose] public section

/-!
Use a common denominator throughout each visit. The grid predicate
and its elementary closure rules are those of WTAP.Algorithm.
-/
noncomputable section
namespace WTAP.Algorithm
open Finset
open scoped Classical

variable {E L I : Type} [Fintype L] [Fintype E]

/-- A common probability denominator. We work with unnormalized integers
throughout, so repeatedly summing weights does not multiply denominators. -/
def Grid (d : ℕ) (x : ℝ) : Prop := ∃ z : ℤ, (d : ℝ) * x = z

namespace Grid
variable {d n : ℕ} {a b : ℝ}

theorem zero : Grid d 0 := ⟨0, by simp⟩
theorem one : Grid d 1 := ⟨d, by simp⟩

theorem sub (ha : Grid d a) (hb : Grid d b) : Grid d (a-b) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  exact ⟨i-j,by rw [mul_sub,hi,hj,Int.cast_sub]⟩

theorem sum {s : Finset I} {x : I → ℝ} (h : ∀ i ∈ s, Grid d (x i)) :
    Grid d (∑ i ∈ s, x i) := by
  classical
  unfold Grid at *
  choose! z hz using h
  exact ⟨∑ i ∈ s, z i, by rw [mul_sum,Int.cast_sum]; exact sum_congr rfl hz⟩

theorem mul (ha : Grid d a) (hb : Grid n b) : Grid (d*n) (a*b) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  exact ⟨i*j,by rw [Int.cast_mul,← hi,← hj,Nat.cast_mul]; ring⟩

theorem enlarge (ha : Grid d a) (h : d ∣ n) : Grid n a := by
  obtain ⟨k,rfl⟩ := h
  simpa only [mul_one] using ha.mul (one (d := k))

theorem min (ha : Grid d a) (hb : Grid d b) : Grid d (Min.min a b) := by
  rcases le_total a b with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

theorem max (ha : Grid d a) (hb : Grid d b) : Grid d (Max.max a b) := by
  rcases le_total a b with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem front [Fintype I] (k : I → ℕ) {x : I → ℝ} (hx : ∀ i, Grid d (x i))
    (ha : Grid d a) (i : I) : Grid d (Orders.front k x a i) :=
  (hx i).min (zero.max (ha.sub (sum fun j _ => hx j)))

end Grid
end WTAP.Algorithm
end

namespace WTAP.Frontier.Codec
open WTAP.Time

theorem on_common {xs : List ℚ} {q : ℚ} (h : q ∈ xs) :
    Algorithm.Grid (common xs) (q : ℝ) := by
  obtain ⟨k, hk⟩ := (common_dvd xs (common xs)).mp (dvd_refl _) q h
  refine ⟨q.num * k,?_⟩
  have he : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num q
  rw [hk,Nat.cast_mul,mul_right_comm,mul_comm _ (q : ℝ),he,Int.cast_mul,Int.cast_natCast]

#print axioms on_common
end WTAP.Frontier.Codec
