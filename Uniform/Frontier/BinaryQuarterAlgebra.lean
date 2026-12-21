module

public import Uniform.Frontier.BinaryBarrier

@[expose] public section


/-! Quadratic incompatibility of the bounds at n = 3, 4, 5, 6
with the time required by the fork of capacities one and zero. -/
noncomputable section
namespace WTAP.BinaryEnvelope.Quarter

set_option maxHeartbeats 800000 in
private theorem estimates {μ c : ℝ} (hm : 0 ≤ μ) (hm' : μ ≤ 1/2)
    (h₄ : c ≤ μ/2 + 3/16) (h₅ : c ≤ 4*μ/5 + 1/20) (h₆ : c ≤ 8*μ/9 + 1/72) :
    let G := 7/4-2*μ
    let B := 1+μ-3*c
    let u := G*c-μ*B
    let L := 7/2*(c-25/64)
    let A := u - 2*G*(G+3*c-2) - (G+μ)*B/4
    0 < A ∧ 3/7*L < A ∧ 29/21*L < u := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have h : 0 ≤ 119/16-49*μ/4 := by linarith
    linarith only [mul_le_mul_of_nonneg_right h₆ h,sq_nonneg (μ-67/176)]
  · have h : 0 ≤ 143/16-49*μ/4 := by linarith
    rcases le_total μ (11/24) with hl|hl
    · have hp : 0 ≤ 69/40-21/20*(μ+11/24) := by linarith
      linarith only [mul_le_mul_of_nonneg_right h₅ h,mul_le_mul_of_nonneg_right hl hp]
    · have hp : 0 ≤ 169/64-21/8*(μ+11/24) := by linarith
      linarith only [mul_le_mul_of_nonneg_right h₄ h,mul_le_mul_of_nonneg_right hl hp]
  · have h : 0 ≤ 37/12-μ := by linarith
    have hp : 0 ≤ (μ+1/2)/2+113/48 := by linarith
    linarith only [mul_le_mul_of_nonneg_right h₄ h,mul_le_mul_of_nonneg_right hm' hp]

private theorem squares {u L v x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hv : v ≤ L) (hu : x+y < u) (hA : 3/7*L < u-x-y) (hB : 29/21*L < u) :
    4*x*y < max u 0 ^ 2 - max v 0 ^ 2 := by
  have hp : 0 ≤ u := (add_nonneg hx hy).trans hu.le
  have hL : x+y < u - 3/7*max L 0 := by
    rcases max_choice L 0 with h|h <;> rw [h] <;> linarith
  have hM : 29/21 * max L 0 ≤ u := by
    rcases max_choice L 0 with h|h <;> rw [h] <;> linarith
  have hs := mul_lt_mul_of_pos_left hL ((add_nonneg hx hy).trans_lt hL)
  have ht := mul_le_mul_of_nonneg_right hL.le (add_nonneg hx hy)
  have hm := mul_le_mul_of_nonneg_right hM (le_max_right L 0)
  rw [max_eq_left hp]
  have hw := max_le_max hv (le_refl (0:ℝ))
  have hz := mul_self_le_mul_self (le_max_right v 0) hw
  linarith only [hs,ht,hm,hz,sq_nonneg (x-y)]

set_option maxHeartbeats 600000 in
theorem incompatible {G μ c : ℝ} (hm : 0 ≤ μ) (hm' : μ ≤ 1/2)
    (he : G + 2*μ = 7/4) (hc : c ≤ μ) (hD : 0 ≤ G+3*c-2)
    (h₄ : c ≤ μ/2 + 3/16) (h₅ : c ≤ 4*μ/5 + 1/20) (h₆ : c ≤ 8*μ/9 + 1/72) :
    let B := 1+μ-3*c
    let u := G*c-μ*B
    2*G*((G+μ)*B)*(G+3*c-2) <
      max u 0 ^ 2 - max (u-(G+μ)*(1-c-μ)) 0 ^ 2 := by
  let B := 1+μ-3*c
  let u := G*c-μ*B
  let L := 7/2*(c-25/64)
  have hG : 0 ≤ G := by linarith
  have hB : 0 ≤ B := by unfold B; linarith only [hc,hm']
  have hv : u-(G+μ)*(1-c-μ) ≤ L := by
    unfold u B L
    rw [show G = 7/4-2*μ by linarith]
    linarith only [sq_nonneg (μ-7/16)]
  have hs := estimates hm hm' h₄ h₅ h₆
  rw [show 7/4-2*μ = G by linarith] at hs
  have hh := squares (x := 2*G*(G+3*c-2)) (y := (G+μ)*B/4)
    (mul_nonneg (by positivity) hD) (by positivity) hv
    (by unfold B; linarith only [hs.1]) hs.2.1 hs.2.2
  convert hh using 1
  · unfold B; ring

end WTAP.BinaryEnvelope.Quarter
end
