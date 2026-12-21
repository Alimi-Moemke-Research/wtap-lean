module

public import Uniform.Frontier.RealBranchCore
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# The finite test for the branch-dependent scalar inequality

The 24-bin integral and 32-bin interpolation are defined by finite sums.
Theorems below reduce real old masses to the knots of these sums, keeping
the cap inside the concavity proof. They then reduce arbitrary grid-step
lengths to the 257 coarse values and one chord comparison per grid step.
All arithmetic in the statements is exact. The finite inequalities that
must be checked for a particular input list are hypotheses of the
reduction, separated from the mathematical proof of its soundness.
-/

namespace WTAP.Cert
open Finset
noncomputable section

theorem clip_nonneg {δ : ℝ} (h : 0 ≤ δ) (x : ℝ) : 0 ≤ clip δ x :=
  le_min h (le_max_left _ _)

private theorem clip_zero {δ x : ℝ} (h : 0 ≤ δ) (hx : x ≤ 0) : clip δ x = 0 := by
  rw [clip, max_eq_left hx, min_eq_right h]

private theorem clip_full {δ x : ℝ} (hx : δ ≤ x) : clip δ x = δ :=
  min_eq_left (hx.trans (le_max_right _ _))

private theorem clip_id {δ x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ δ) : clip δ x = x := by
  rw [clip, max_eq_right hx, min_eq_right hx']

private theorem clip_mono (δ : ℝ) {x y : ℝ} (h : x ≤ y) : clip δ x ≤ clip δ y :=
  min_le_min le_rfl (max_le_max le_rfl h)

private theorem sum_clips (D : ℝ) (n : ℕ) :
    ∑ j ∈ range n, clip (1/24) (D - j/24) =
    max 0 D - max 0 (D - n/24) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    unfold clip
    rcases le_total D ((n:ℝ)/24) with h|h
    · rw [max_eq_left (show D - n/24 ≤ 0 by linarith),
          max_eq_left (show D - (n+1:ℝ)/24 ≤ 0 by linarith),
          min_eq_right (by norm_num : (0:ℝ) ≤ 1/24)]
      ring
    · rw [max_eq_right (show 0 ≤ D - n/24 by linarith)]
      rcases le_total D (((n:ℝ)+1)/24) with hn|hn
      · rw [max_eq_left (show D - (n+1:ℝ)/24 ≤ 0 by linarith),
            min_eq_right (show D - n/24 ≤ 1/24 by linarith)]
        ring
      · rw [max_eq_right (show 0 ≤ D - (n+1:ℝ)/24 by linarith),
            min_eq_left (show 1/24 ≤ D - n/24 by linarith)]
        ring

private theorem clips_diff {x y : ℝ} (h : x ≤ y) :
    ∑ j ∈ range 24, (clip (1/24) (y - j/24) - clip (1/24) (x - j/24)) ≤ y - x := by
  rw [sum_sub_distrib, sum_clips, sum_clips]
  have hv := max_le_max (le_refl (0:ℝ)) (sub_le_sub_right h ((24:ℕ) / (24:ℝ)))
  have hb : max 0 y ≤ max 0 x + (y-x) := by
    apply max_le
    · linarith [le_max_left (0:ℝ) x]
    · linarith [le_max_right (0:ℝ) x]
  linarith


/-- The sum representation gives conventional linear interpolation,
including grid endpoints. -/
theorem bonus_on_cell (p : ℕ → ℝ) (j : ℕ) (hj : j < 32)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    bonus p ((j+s)/32) = (1-s) * p j + s * p (j+1) := by
  let v (k : ℕ) := (p (k+1) - p k) * clip 1 (32*((j+s)/32) - k)
  have cut : ∑ k ∈ range 32, v k = ∑ k ∈ range (j+1), v k := by
    symm
    apply sum_subset (range_mono (show j+1 ≤ 32 by omega))
    intro k _ h
    have hk : (j:ℝ)+1 ≤ k := by
      exact_mod_cast show j+1 ≤ k by simpa [mem_range] using h
    unfold v
    rw [clip_zero (by norm_num) (by linarith), mul_zero]
  have early : ∑ k ∈ range j, v k = ∑ k ∈ range j, (p (k+1) - p k) := by
    apply sum_congr rfl
    intro k h
    have hk : (k:ℝ)+1 ≤ j := by
      exact_mod_cast show k+1 ≤ j from mem_range.mp h
    unfold v
    rw [clip_full (by linarith), mul_one]
  have last : v j = (p (j+1)-p j)*s := by
    unfold v
    rw [show 32*((j+s)/32) - (j:ℝ) = s by ring, clip_id hs hs']
  change p 0 + (∑ k ∈ range 32, v k) = _
  rw [cut, sum_range_succ, early, last, sum_range_sub]
  ring

theorem response_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ response x ∧ response x ≤ x ∧ response x ≤ 1 := by
  unfold response
  exact ⟨le_min hx (le_min (by linarith) zero_le_one), min_le_left _ _,
    (min_le_right _ _).trans (min_le_right _ _)⟩

theorem gain_zero (w : ℕ → ℝ) (D : ℝ) : gain w 0 D = 0 := by
  have hz : response 0 = 0 := le_antisymm (response_bounds le_rfl).2.1
    (response_bounds le_rfl).1
  simp [gain, hz]

theorem gain_mono (w : ℕ → ℝ) (hw : ∀ j < 24, 0 ≤ w j)
    {a s t : ℝ} (ha : 0 ≤ a) (hst : s ≤ t) : gain w a s ≤ gain w a t := by
  apply sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_right (clip_mono _ (sub_le_sub_right hst _))
    (response_bounds (mul_nonneg ha (hw j (mem_range.mp hj)))).1

private theorem gain_diff_bound (w : ℕ → ℝ) (a : ℝ) {c s t : ℝ}
    (hst : s ≤ t) (hc : 0 ≤ c) (hb : ∀ j < 24, response (a * w j) ≤ c) :
    gain w a t - gain w a s ≤ c * (t - s) := by
  unfold gain
  rw [← sum_sub_distrib]
  apply le_trans _ (mul_le_mul_of_nonneg_left (clips_diff hst) hc)
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  rw [← sub_mul, mul_comm c]
  exact mul_le_mul_of_nonneg_left (hb j (mem_range.mp hj))
    (sub_nonneg.mpr (clip_mono _ (sub_le_sub_right hst _)))

theorem gain_bound (w : ℕ → ℝ) (hw : ∀ j < 24, 0 ≤ w j ∧ w j ≤ 2.5)
    (a s t δ : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ δ) (hst : s ≤ t + δ) :
    gain w a s ≤ gain w a t + 2.5 * a * δ := by
  refine (gain_mono w (fun j hj => (hw j hj).1) ha hst).trans ?_
  have h := gain_diff_bound w a (le_add_of_nonneg_right hd : t ≤ t+δ)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2.5) ha) (fun j hj => by
      have hh := hw j hj
      exact (response_bounds (mul_nonneg ha hh.1)).2.1.trans
        ((mul_le_mul_of_nonneg_left hh.2 ha).trans_eq (mul_comm _ _)))
  linarith

theorem gain_lipschitz (w : ℕ → ℝ) (hw : ∀ j < 24, 0 ≤ w j)
    {a s t : ℝ} (ha : 0 ≤ a) (hst : s ≤ t) : gain w a t - gain w a s ≤ t - s := by
  simpa only [one_mul] using gain_diff_bound w a hst zero_le_one
    (fun j hj => (response_bounds (mul_nonneg ha (hw j hj))).2.2)


private theorem mix_le {α β l₁ l₂ r₁ r₂ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hl : l₁ ≤ l₂) (hr : r₁ ≤ r₂) :
    α*l₁ + β*r₁ ≤ α*l₂ + β*r₂ :=
  add_le_add (mul_le_mul_of_nonneg_left hl hα) (mul_le_mul_of_nonneg_left hr hβ)

private theorem mix_min {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (x y u v : ℝ) :
    α * min x y + β * min u v ≤ min (α*x+β*u) (α*y+β*v) :=
  le_min (mix_le hα hβ (min_le_left _ _) (min_le_left _ _))
    (mix_le hα hβ (min_le_right _ _) (min_le_right _ _))

theorem response_concave {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α+β = 1)
    (x y : ℝ) : α * response x + β * response y ≤ response (α*x+β*y) := by
  unfold response
  apply (mix_min hα hβ _ _ _ _).trans
  apply min_le_min le_rfl
  apply (mix_min hα hβ _ _ _ _).trans
  apply min_le_min <;> linarith

theorem gain_concave (w : ℕ → ℝ) (D u v α β : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α+β = 1) :
    α * gain w u D + β * gain w v D ≤ gain w (α*u+β*v) D := by
  unfold gain
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [mul_left_comm α, mul_left_comm β, ← mul_add, add_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (response_concave hα hβ hab _ _)
    (clip_nonneg (by norm_num) _)

/-- The expression tested at the candidates in (19). -/
def loss (w p : ℕ → ℝ) (μ Y a q : ℝ) : ℝ :=
  gain w a (Y - μ*q) + min (μ*a) (bonus p q)

theorem loss_concave (w p : ℕ → ℝ) (μ Y q u v α β : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α+β = 1) :
    α * loss w p μ Y u q + β * loss w p μ Y v q ≤ loss w p μ Y (α*u+β*v) q := by
  have hh := mix_min hα hβ (μ*u) (bonus p q) (μ*v) (bonus p q)
  rw [show α*(μ*u)+β*(μ*v) = μ*(α*u+β*v) by ring, ← add_mul, hab, one_mul] at hh
  unfold loss
  linarith only [hh, gain_concave w (Y - μ*q) u v α β hα hβ hab]

/-- Endpoints plus both families of knots. Extra points outside the
admissible range are discarded by the tests below. -/
def knots (μ Y B : ℝ) : Finset ℝ :=
  {0,B} ∪ ((range 33).image fun j : ℕ => (j:ℝ)/32) ∪
    ((range 25).image fun j : ℕ => (Y - (j:ℝ)/24)/μ)

private theorem mem_bonus (μ Y B : ℝ) {j : ℕ} (hj : j ≤ 32) :
    (j:ℝ)/32 ∈ knots μ Y B := by
  exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hj))))

private theorem mem_gain (μ Y B : ℝ) {j : ℕ} (hj : j ≤ 24) :
    (Y - (j:ℝ)/24)/μ ∈ knots μ Y B := by
  exact mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hj)))

private theorem bracket (μ Y B q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ B) :
    ∃ l ∈ knots μ Y B, ∃ u ∈ knots μ Y B,
      0 ≤ l ∧ u ≤ B ∧ l ≤ q ∧ q ≤ u ∧
      (∀ x ∈ knots μ Y B, x ≤ l ∨ u ≤ x) := by
  let S := knots μ Y B
  let L := S.filter (· ≤ q)
  let U := S.filter (q ≤ ·)
  have hl : 0 ∈ L := mem_filter.mpr ⟨by simp [S, knots], hq⟩
  have hu : B ∈ U := mem_filter.mpr ⟨by simp [S, knots], hq'⟩
  have hl' : L.Nonempty := ⟨_, hl⟩
  have hu' : U.Nonempty := ⟨_, hu⟩
  obtain ⟨l₁,l₂⟩ := mem_filter.mp (max'_mem L hl')
  obtain ⟨u₁,u₂⟩ := mem_filter.mp (min'_mem U hu')
  refine ⟨_,l₁,_,u₁,le_max' _ _ hl,min'_le _ _ hu,l₂,u₂,?_⟩
  intro x hx
  rcases le_total x q with h|h
  · exact Or.inl (le_max' _ _ (mem_filter.mpr ⟨hx,h⟩))
  · exact Or.inr (min'_le _ _ (mem_filter.mpr ⟨hx,h⟩))


private theorem clip_mix {α β δ x y : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hab : α+β = 1) (hd : 0 ≤ δ)
    (hz : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0))
    (hf : (δ ≤ x ∧ δ ≤ y) ∨ (x ≤ δ ∧ y ≤ δ)) :
    clip δ (α*x+β*y) = α*clip δ x + β*clip δ y := by
  rcases hz with h|h
  · have h0 := mix_le hα hβ h.1 h.2
    rcases hf with k|k
    · have h1 := mix_le hα hβ k.1 k.2
      rw [← add_mul, hab, one_mul] at h1
      rw [clip_full h1, clip_full k.1, clip_full k.2, ← add_mul, hab, one_mul]
    · have h1 := mix_le hα hβ k.1 k.2
      rw [← add_mul, hab, one_mul] at h1
      rw [clip_id (by simpa using h0) h1, clip_id h.1 k.1, clip_id h.2 k.2]
  · have h0 := mix_le hα hβ h.1 h.2
    rw [clip_zero hd (by simpa using h0), clip_zero hd h.1, clip_zero hd h.2]
    ring

private theorem bonus_mix (p : ℕ → ℝ) {μ Y B α β l u : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hab : α+β = 1) (hlu : l ≤ u)
    (hn : ∀ x ∈ knots μ Y B, x ≤ l ∨ u ≤ x) :
    bonus p (α*l+β*u) = α * bonus p l + β * bonus p u := by
  unfold bonus
  rw [mul_add α, mul_add β, mul_sum, mul_sum, add_add_add_comm,
    ← add_mul, hab, one_mul, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' : j < 32 := mem_range.mp hj
  have hz := hn _ (mem_bonus μ Y B (le_of_lt hj'))
  have hf := hn _ (mem_bonus μ Y B (show j+1 ≤ 32 from hj'))
  rw [Nat.cast_add, Nat.cast_one] at hf
  rw [show 32*(α*l+β*u) - j = α*(32*l-j) + β*(32*u-j) by
        linarith only [congrArg (fun x => x * (j:ℝ)) hab],
      clip_mix hα hβ hab (by norm_num) (by
        rcases hz with h|h
        · left; constructor <;> linarith
        · right; constructor <;> linarith)
        (by
        rcases hf with h|h
        · left; constructor <;> linarith
        · right; constructor <;> linarith)]
  ring

private theorem gain_mix (w : ℕ → ℝ) (a : ℝ) {μ Y B α β l u : ℝ} (hμ : 0 < μ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α+β = 1) (hlu : l ≤ u)
    (hn : ∀ x ∈ knots μ Y B, x ≤ l ∨ u ≤ x) :
    gain w a (Y - μ*(α*l+β*u)) = α * gain w a (Y - μ*l) + β * gain w a (Y - μ*u) := by
  unfold gain
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hj' : j < 24 := mem_range.mp hj
  have hz := hn _ (mem_gain μ Y B (le_of_lt hj'))
  have hf := hn _ (mem_gain μ Y B (show j+1 ≤ 24 from hj'))
  rw [Nat.cast_add, Nat.cast_one] at hf
  have hd := mul_le_mul_of_nonneg_left hlu hμ.le
  rw [show Y - μ*(α*l+β*u) - j/24 = α*(Y - μ*l - j/24) + β*(Y - μ*u - j/24) by
        linarith only [congrArg (fun x => x * (Y - (j:ℝ)/24)) hab],
      clip_mix hα hβ hab (by norm_num) (by
        rcases hz with h|h
        · have hh := (div_le_iff₀ hμ).mp h
          right; constructor <;> linarith only [hd, hh]
        · have hh := (le_div_iff₀ hμ).mp h
          left; constructor <;> linarith only [hd, hh])
        (by
        rcases hf with h|h
        · have hh := (div_le_iff₀ hμ).mp h
          right; constructor <;> linarith only [hd, hh]
        · have hh := (le_div_iff₀ hμ).mp h
          left; constructor <;> linarith only [hd, hh])]
  ring


private theorem weights {l q u : ℝ} (hl : l ≤ q) (hu : q ≤ u) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α+β = 1 ∧ q = α*l + β*u := by
  rcases (hl.trans hu).eq_or_lt with h|h
  · exact ⟨1,0,by norm_num,le_rfl,by norm_num,by linarith⟩
  have hd : 0 < u-l := sub_pos.mpr h
  refine ⟨(u-q)/(u-l), (q-l)/(u-l), div_nonneg (by linarith) hd.le,
    div_nonneg (by linarith) hd.le, ?_, ?_⟩
  · rw [← add_div, div_eq_iff hd.ne']
    ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd.ne']
    ring

/-- All old masses are controlled just by (19) and the two endpoints.
The cap on the bonus needs no extra knot. -/
theorem loss_ge_of_knots (w p : ℕ → ℝ) (μ Y a B b : ℝ) (hμ : 0 < μ)
    (ht : ∀ q ∈ knots μ Y B, 0 ≤ q → q ≤ B → b ≤ loss w p μ Y a q)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ B) :
    b ≤ loss w p μ Y a q := by
  obtain ⟨l,hl,u,hu,hl0,huB,hlq,hqu,hn⟩ := bracket μ Y B q hq hq'
  have hlu := hlq.trans hqu
  obtain ⟨α,β,hα,hβ,hab,he⟩ := weights hlq hqu
  have hlo := ht _ hl hl0 (hlu.trans huB)
  have hup := ht _ hu (hl0.trans hlu) huB
  have mix := mix_le hα hβ hlo hup
  rw [← add_mul, hab, one_mul] at mix
  refine mix.trans ?_
  unfold loss
  have cap := mix_min hα hβ (μ*a) (bonus p l) (μ*a) (bonus p u)
  rw [← add_mul, hab, one_mul] at cap
  rw [he, bonus_mix p hα hβ hab hlu hn, gain_mix w a hμ hα hβ hab hlu hn]
  linarith only [cap]

/-- Every proposed coarse lower value L must lie below every candidate
in this row. An exact minimizer or identity between tables is not needed. -/
def KnotTests (w p : ℕ → ℝ) (μ Q : ℝ) (z : ℕ → ℝ) (L : ℕ → ℕ → ℝ) : Prop :=
  ∀ i < 16384, ∀ h ≤ 256,
    let Y := z i + μ * node i
    let B := min (node i) Q
    ∀ q ∈ knots μ Y B, 0 ≤ q → q ≤ B → L i h ≤ loss w p μ Y (coarse h) q

/-- Equation (20). The form here is unscaled. -/
def ChordTests (μ : ℝ) (z : ℕ → ℝ) (L : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i < j → j ≤ 16384 →
    let d := j - i
    let h := (d+63) / 64
    let s := 64*h - d
    z i - z j - μ * (d:ℝ) / 16384 + 7 * d / (2 * (16384:ℝ)^2) ≤
      ((s:ℝ) * L i (h-1) + (64-(s:ℝ)) * L i h) / 64

private theorem coarse_split (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 16384) :
    let h := (d+63) / 64
    let s := 64*h - d
    1 ≤ h ∧ h ≤ 256 ∧ (s:ℝ) ≤ 64 ∧
    (d:ℝ)/16384 = ((s:ℝ)/64) * coarse (h-1) + ((64-(s:ℝ))/64) * coarse h := by
  intro h s
  have hh : 1 ≤ h := by unfold h; omega
  have hs : s ≤ 64 := by unfold s h; omega
  have hs' : s+d = 64*h := by unfold s h; omega
  refine ⟨hh,by unfold h; omega, by exact_mod_cast hs,?_⟩
  have hs'' : (s:ℝ)+d = 64*h := by exact_mod_cast hs'
  unfold coarse
  rw [Nat.cast_sub hh, Nat.cast_one]
  linarith only [hs'']


/-- The finite knot and chord tests imply (18) for every admissible old
mass and this row, including a final chord going past the available mass. -/
theorem grid_step (w p : ℕ → ℝ) (μ Q : ℝ) (z : ℕ → ℝ) (L : ℕ → ℕ → ℝ)
    (hμ : 0 < μ) (hc : ChordTests μ z L) (hk : KnotTests w p μ Q z L)
    (i j : ℕ) (hij : i < j) (hj : j ≤ 16384)
    (q : ℝ) (hq : 0 ≤ q) (hqi : q ≤ node i) (hqQ : q ≤ Q) :
    let a := node j - node i
    z i - μ*a - gain w a (z i + μ*(node i-q)) - min (μ*a) (bonus p q) + 3.5*a/16384 ≤ z j := by
  intro a
  let d := j - i
  let h := (d+63) / 64
  let s := 64*h - d
  let Y := z i + μ*node i
  let B := min (node i) Q
  have ha : a = (d:ℝ)/16384 := by
    unfold a d node
    rw [Nat.cast_sub hij.le, sub_div]
  obtain ⟨_,hh,hs,hstep⟩ := coarse_split d (by unfold d; omega) (by unfold d; omega)
  have ha' : a = ((s:ℝ)/64)*coarse (h-1)+((64-(s:ℝ))/64)*coarse h := ha.trans hstep
  have lower (x : ℕ) (hx : x ≤ 256) : L i x ≤ loss w p μ Y (coarse x) q :=
    loss_ge_of_knots w p μ Y (coarse x) B (L i x) hμ
      (hk i (lt_of_lt_of_le hij hj) x hx) q hq (le_min hqi hqQ)
  have hα : 0 ≤ (s:ℝ)/64 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hβ : 0 ≤ (64-(s:ℝ))/64 := div_nonneg (sub_nonneg.mpr hs) (by norm_num)
  have estimate := (mix_le hα hβ (lower (h-1) (le_trans (Nat.sub_le _ _) hh))
    (lower h hh)).trans (loss_concave w p μ Y q _ _ _ _ hα hβ (by ring))
  rw [← ha', loss, show Y - μ*q = z i + μ*(node i-q) by unfold Y; ring] at estimate
  have test : z i - z j - μ * (d:ℝ) / 16384 + 7 * d / (2 * (16384:ℝ)^2) ≤
      ((s:ℝ) * L i (h-1) + (64-(s:ℝ)) * L i h) / 64 := hc i j hij hj
  rw [ha] at estimate ⊢
  linarith only [estimate,test]

#print axioms bonus_on_cell
#print axioms grid_step

end
end WTAP.Cert
