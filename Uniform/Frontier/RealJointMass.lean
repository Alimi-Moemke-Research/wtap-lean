module

public import Uniform.Frontier.RealJointBuy

@[expose] public section

/-!
The local marginal budget and the gain on the missing old atoms transfer
to the distribution of unions, including when retained mass is zero.
-/
noncomputable section
namespace WTAP.Frontier.JointBuy
open Finset Orders
open scoped Classical

variable {E C L R Ω : Type} [Fintype C]

/-- Weighted averaging over the marked list, before the union with
the old state. Zero retained mass is covered by the same statement. -/
theorem weighted_marked [DecidableEq Ω] {D : Local.Law (Ω × R)}
    (K : D.ι → Local.Law (Finset C)) (A : Finset Ω) (P : Finset C → Prop)
    {B : C → ℝ} (hB : ∀ c, 0 ≤ B c) {G : ℝ} (hzero : (∑ c, B c) = 0 → G ≤ 0)
    (r : C → R → ℝ)
    (hgain : ∀ c, 0 < B c → G ≤ D.avg (fun t => if t.1 ∈ A then r c t.2 else 0))
    (hloc : ∀ i, ∑ c, B c * r c (D.out i).2 ≤ (∑ c, B c) * (K i).prob P) :
    G ≤ ∑ i, D.mass i * (if (D.out i).1 ∈ A then (K i).prob P else 0) := by
  rcases (sum_nonneg (s := univ) (fun c _ => hB c)).eq_or_lt with he|ha
  · apply (hzero he.symm).trans
    apply sum_nonneg
    intro i _
    apply mul_nonneg (D.nonneg i)
    split
    · exact (K i).prob_nonneg _
    · exact le_rfl
  apply le_of_mul_le_mul_left _ ha
  rw [sum_mul]
  calc
    _ ≤ ∑ c, B c * D.avg (fun t => if t.1 ∈ A then r c t.2 else 0) := by
      apply sum_le_sum
      intro c _
      rcases (hB c).eq_or_lt with h|h
      · rw [← h,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (hgain c h) (hB c)
    _ ≤ _ := by
      simp only [Local.Law.avg,mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      by_cases h : (D.out i).1 ∈ A
      · simp only [ite_eq_left h]
        rw [mul_left_comm (∑ c, B c) (D.mass i)]
        exact le_trans (le_of_eq (by rw [mul_sum]; exact sum_congr rfl fun c _ => by ring))
          (mul_le_mul_of_nonneg_left (hloc i) (D.nonneg i))
      · simp [h]

variable [Fintype Ω] [Fintype L] {old : Law L} {allowed : Finset L}

theorem buy_spec [DecidableEq Ω] (order : Ω → Finset L)
    (D : Local.Law (Ω × R)) (K : D.ι → Local.Law (Finset C))
    (hused : Uses old allowed) (label : C → L) (path : L → Finset E)
    (paths : C → Finset E) (hsub : ∀ c, paths c ⊆ path (label c))
    (ho : ∀ φ : Finset L → ℝ, D.avg (fun t => φ (order t.1)) = ∑ o, old.p o * φ o)
    {x : C → ℝ} (hx : ∀ c, 0 ≤ x c) {w : C → R → ℝ} {g : ℝ}
    (hm : ∀ c, D.avg (fun t => w c t.2) ≤ g)
    (hp : ∀ i c, (K i).prob (fun S => c ∈ S) ≤ x c * w c (D.out i).2)
    {G : E → ℝ}
    (hh : ∀ e, G e ≤ ∑ i, D.mass i * (if (D.out i).1 ∈ missed order old path e then
      (K i).prob (fun S => Local.Hits paths S e) else 0)) :
    let V := buy order D K label
    Uses V (allowed ∪ univ.image label) ∧
    (∀ l, V.marg l - old.marg l ≤ ∑ c ∈ univ.filter (fun c => label c = l), g * x c) ∧
    (∀ e, V.miss path e ≤ old.miss path e) ∧
    (∀ e, V.miss path e ≤ old.miss path e - G e) := by
  have hold : Preserves (pairs order D K) old := by
    intro φ
    rw [pairs_avg]
    simp only [Local.Law.avg_const]
    exact ho φ
  have hpay (c : C) : (pairs order D K).prob (fun v => c ∈ v.2) ≤ g * x c := by
    rw [Local.Law.prob,pairs_avg]
    apply le_trans _ (mul_le_mul_of_nonneg_right (hm c) (hx c))
    rw [Local.Law.avg, sum_mul]
    apply sum_le_sum
    intro i _
    rw [mul_assoc, mul_comm (w c _)]
    exact mul_le_mul_of_nonneg_left (hp i c) (D.nonneg i)
  have hmiss (e : E) := update_miss hold label path hsub e
  refine ⟨enlarged_support hused label (update_possible hold label),
    update_marg hold label hpay, ?_, ?_⟩
  · intro e
    exact (le_add_of_nonneg_right ((pairs order D K).prob_nonneg _)).trans (hmiss e)
  · intro e
    apply le_sub_iff_add_le.mpr
    apply le_trans _ (hmiss e)
    apply add_le_add le_rfl
    refine (hh e).trans_eq ?_
    rw [Local.Law.prob,pairs_avg]
    apply sum_congr rfl
    intro i _
    by_cases h : order (D.out i).1 ∈ missing old path e
    · simp [missed,h,Local.Law.prob]
    · simp [missed,h,Local.bit]

#print axioms weighted_marked
#print axioms buy_spec
end WTAP.Frontier.JointBuy
