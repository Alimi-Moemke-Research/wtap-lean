module

public import Uniform.Frontier.RealPricesCore
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Paying simultaneously for all suffixes

The time coordinate is the common parent-before-child order of the vertices.
Unused stages of an edge have zero incidence and zero requests.
-/

open Finset
noncomputable section
namespace WTAP.Price

section Separation
variable {K I : Type*} [Fintype K] [Fintype I]

/-- Dominance of each nonnegative linear test by some point of a finite family
implies simultaneous domination by a single mixture. -/
theorem dominate (z : I → K → ℝ) (r : K → ℝ)
    (test : ∀ p : K → ℝ, (∀ k, 0 ≤ p k) →
      ∃ i, ∑ k, p k * r k ≤ ∑ k, p k * z i k) :
    ∃ (T : Type) (_ : Fintype T) (w : T → ℝ) (π : T → I),
      (∀ t, 0 ≤ w t) ∧ (∑ t, w t = 1) ∧ ∀ k, r k ≤ ∑ t, w t * z (π t) k := by
  classical
  have hn : ¬ Disjoint (convexHull ℝ (Set.range z)) (Set.Ici r) := by
    intro hd
    obtain ⟨f, u, v, hu, huv, hv⟩ :=
      geometric_hahn_banach_compact_closed (convex_convexHull ℝ _)
        ((Set.finite_range z).isCompact_convexHull ℝ) (convex_Ici r) isClosed_Ici hd
    let e : K → K → ℝ := fun i j => if i = j then 1 else 0
    have hr : v < f r := hv r (Set.mem_Ici.mpr le_rfl)
    have hp : ∀ i, 0 ≤ f (e i) := by
      intro i
      by_contra! h
      let t := (v - f r) / f (e i)
      have ht : 0 ≤ t := div_nonneg_of_nonpos (sub_nonpos.mpr hr.le) h.le
      have hb : r + t • e i ∈ Set.Ici r := by
        intro j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, le_add_iff_nonneg_right]
        exact mul_nonneg ht (by unfold e; split <;> simp)
      have hh := hv _ hb
      rw [map_add, map_smul, smul_eq_mul, show t * f (e i) = v - f r from
          div_mul_cancel₀ _ h.ne] at hh
      linarith
    have expand (x : K → ℝ) : ∑ i, f (e i) * x i = f x := by
      have sumx : ∑ i, x i • e i = x := by
        ext j
        simp [Finset.sum_apply, e]
      calc
        _ = ∑ i, f (x i • e i) := by simp [mul_comm]
        _ = _ := by rw [← map_sum, sumx]
    obtain ⟨i, hi⟩ := test (fun i => f (e i)) hp
    rw [expand r, expand (z i)] at hi
    have hzi := hu (z i) (subset_convexHull ℝ _ (Set.mem_range_self i))
    linarith
  obtain ⟨x, hx, hr⟩ := Set.not_disjoint_iff.mp hn
  obtain ⟨T, ft, w, a, hn, ho, ha, he⟩ := mem_convexHull_iff_exists_fintype.mp hx
  choose π hp using (show ∀ t, ∃ i, z i = a t from ha)
  refine ⟨T, ft, w, π, hn, ho, ?_⟩
  intro k
  have hk : r k ≤ x k := hr k
  simpa [← he, Finset.sum_apply, hp] using hk
end Separation

section Suffixes
variable {V E L : Type*} [Fintype V] [LinearOrder V] [Fintype E] [Fintype L]

def cumulative (w : V → ℝ) (t : V) := ∑ v, if v ≤ t then w v else 0

theorem suffix_dot (w x : V → ℝ) :
    ∑ v, w v * suffix v x = ∑ t, cumulative w t * x t := by
  simp only [suffix, cumulative, mul_sum, sum_mul]
  rw [sum_comm]
  simp [mul_ite, ite_mul]

theorem cumulative_bounds (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (t : V) :
    0 ≤ cumulative w t ∧ cumulative w t ≤ ∑ v, w v := by
  constructor
  · exact sum_nonneg fun v _ => by split <;> simp [hw]
  · exact sum_le_sum fun v _ => by split <;> simp [hw]

theorem cumulative_mono (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    Monotone (cumulative w) := by
  intro s t hst
  apply sum_le_sum
  intro v _
  by_cases hs : v ≤ s
  · simp [hs, hs.trans hst]
  · simp [hs]; split <;> simp [hw]

def profit (p m : E → V → ℝ) := ∑ e, ∑ v, p e v * m e v

def Pure (b : L → ℝ) (π : L → Choice) (l : L) (c : Choice) :=
  if π l = c then b l else 0

omit [LinearOrder V] in
theorem pure_profit (M : L → Choice → E → V → ℝ) (b : L → ℝ)
    (π : L → Choice) (p : E → V → ℝ) :
    profit p (load M (Pure b π)) = ∑ l, b l * profit p (M l (π l)) := by
  simp only [profit, load, Pure, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true,
    mul_sum]
  conv_lhs =>
    arg 2
    ext e
    rw [sum_comm]
  rw [sum_comm]
  simp only [mul_left_comm]

omit [Fintype E] in
theorem mix_load {T : Type} [Fintype T] (w : T → ℝ) (a : T → L → Choice → ℝ)
    (M : L → Choice → E → V → ℝ) (e : E) (s : V) :
    (∑ t, w t * suffix s (load M (a t) e)) =
    suffix s (load M (fun l c => ∑ t, w t * a t l c) e) := by
  simp only [suffix, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases h : s ≤ v
  · simp only [h, ite_true, load, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    rw [sum_comm]
  · simp [h]

/-- A proof for each price vector may use a different best response. The
conclusion fixes one split before the suffix and the edge are specified. -/
theorem split_of_prices (M : L → Choice → E → V → ℝ)
    (b : L → ℝ) (hb : ∀ l, 0 ≤ b l) (R : E → V → ℝ) (k : ℝ)
    (hp : ∀ (p : E → V → ℝ) (P : E → ℝ), (∀ e, 0 ≤ P e) →
      (∀ e v, 0 ≤ p e v ∧ p e v ≤ P e) → (∀ e, Monotone (p e)) →
      ∃ π : L → Choice, profit p R - k * ∑ e, P e ≤
        ∑ l, b l * profit p (M l (π l))) :
    ∃ w : L → Choice → ℝ, (∀ l c, 0 ≤ w l c) ∧ (∀ l, ∑ c, w l c = b l) ∧
      ∀ e v, suffix v (R e) - k ≤ suffix v (load M w e) := by
  classical
  let z : (L → Choice) → (E × V) → ℝ := fun π i =>
    suffix i.2 (load M (Pure b π) i.1)
  let r : (E × V) → ℝ := fun i => suffix i.2 (R i.1) - k
  have test : ∀ q : E × V → ℝ, (∀ i, 0 ≤ q i) →
      ∃ π, ∑ i, q i * r i ≤ ∑ i, q i * z π i := by
    intro q hq
    let w : E → V → ℝ := fun e t => q (e,t)
    let p : E → V → ℝ := fun e => cumulative (w e)
    have hw (e : E) (v : V) : 0 ≤ w e v := hq _
    obtain ⟨π, hπ⟩ := hp p (fun e => ∑ v, w e v)
      (fun e => sum_nonneg fun v _ => hw e v)
      (fun e => cumulative_bounds _ (hw e)) (fun e => cumulative_mono _ (hw e))
    rw [← pure_profit] at hπ
    refine ⟨π, ?_⟩
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    change ∑ e, ∑ v, w e v * (suffix v (R e) - k) ≤
      ∑ e, ∑ v, w e v * suffix v (load M (Pure b π) e)
    simp only [mul_sub, sum_sub_distrib, suffix_dot, ← sum_mul]
    rw [mul_comm k] at hπ
    exact hπ
  obtain ⟨T, ft, w, π, hw, hw1, hz⟩ := dominate z r test
  refine ⟨fun l c => ∑ t, w t * Pure b (π t) l c, ?_, ?_, ?_⟩
  · exact fun l c => sum_nonneg fun t _ => mul_nonneg (hw t) (by unfold Pure; split <;> simp [hb])
  · intro l
    rw [sum_comm]
    simp only [Pure, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, ← sum_mul, hw1, one_mul]
  · intro e v
    simpa only [z, r, mix_load] using hz (e,v)
end Suffixes


/-! ## Heights and finite summation by parts -/

section Flow
variable {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E]

theorem green_vertex (D : Tree V E) (v : V) (k : ℝ) (b : E → ℝ)
    (div : ∀ u, flow D.src b u - flow D.dst b u ≤ if u = v then k else 0)
    (h : V → ℝ) (hn : ∀ u, 0 ≤ h u) :
    ∑ e, (h (D.src e) - h (D.dst e)) * b e ≤ k * h v := by
  rw [by_parts]
  refine le_trans (sum_le_sum (s := univ) (fun u _ =>
    mul_le_mul_of_nonneg_left (div u) (hn u))) ?_
  simp [mul_ite, mul_comm]

/-- Every length function on an oriented forest is a gradient. -/
theorem gradients (D : Tree V E) (p : E → ℝ) :
    ∃ d : V → ℝ, ∀ e, d (D.dst e) = d (D.src e) + p e := by
  classical
  let step (u : V) (y : ∀ v, v < u → ℝ) : ℝ :=
    if h : ∃ e, D.dst e = u then
      y (D.src h.choose) ((D.down _).trans_eq h.choose_spec) + p h.choose
    else 0
  let d := wellFounded_lt.fix (C := fun _ : V => ℝ) step
  refine ⟨d, ?_⟩
  intro e
  have he : ∃ f, D.dst f = D.dst e := ⟨e, rfl⟩
  have h : d (D.dst e) = step (D.dst e) (fun v _ => d v) :=
    wellFounded_lt.fix_eq (C := fun _ : V => ℝ) step (D.dst e)
  simp only [step,dite_eq_left he] at h
  rw [D.single he.choose_spec] at h
  exact h


/-- Longest terminal heights by well-founded recursion. -/
theorem longest (D : Tree V E) (P : E → ℝ) :
    ∃ H : V → ℝ, (∀ v, 0 ≤ H v) ∧ (∀ e, P e + H (D.dst e) ≤ H (D.src e)) ∧
      ∀ v, H v = 0 ∨ ∃ e, D.src e = v ∧ H v = P e + H (D.dst e) := by
  classical
  let f (u : V) (y : ∀ v, v > u → ℝ) (e : E) : ℝ :=
    if h : D.src e = u then P e + y (D.dst e) (h ▸ D.down e) else 0
  let step (u : V) (y : ∀ v, v > u → ℝ) : ℝ :=
    if hn : (univ : Finset E).Nonempty then max 0 (univ.sup' hn (f u y)) else 0
  let H := wellFounded_gt.fix (C := fun _ : V => ℝ) step
  have he (v) : H v = step v (fun u _ => H u) :=
    wellFounded_gt.fix_eq (C := fun _ : V => ℝ) step v
  refine ⟨H, ?_, ?_, ?_⟩
  · intro v
    rw [he]
    unfold step
    split
    · exact le_max_left _ _
    · exact le_rfl
  · intro e
    have hn : (univ : Finset E).Nonempty := ⟨e,mem_univ _⟩
    rw [he (D.src e)]
    unfold step
    rw [dite_eq_left hn]
    refine le_trans ?_ (le_max_right _ _)
    have h := Finset.le_sup' (s := univ) (f (D.src e) (fun u _ => H u)) (mem_univ e)
    simpa only [f, dite_eq_left rfl] using h
  · intro v
    by_cases hz : H v = 0
    · exact Or.inl hz
    right
    have hh := he v
    unfold step at hh
    split at hh
    next hn =>
      obtain ⟨e, _, heq⟩ := Finset.exists_mem_eq_sup' hn (f v (fun u _ => H u))
      rw [heq] at hh
      unfold f at hh
      split at hh
      next h =>
        refine ⟨e, h, ?_⟩
        rcases max_choice (0 : ℝ) (P e + H (D.dst e)) with h0 | h1
        · exact (hz (hh.trans h0)).elim
        · exact hh.trans h1
      next => exact (hz (by simpa using hh)).elim
    next => exact (hz hh).elim

/-- All branches except one longest branch can be paid for at every vertex.
This larger cutoff also works in place of the second largest length. -/
def cutoff (D : Tree V E) (P : E → ℝ) (H : V → ℝ) (v : V) :=
  flow D.src (fun e => P e + H (D.dst e)) v - H v

theorem cutoff_sum (D : Tree V E) (P : E → ℝ) (H : V → ℝ) (hH : ∀ v, 0 ≤ H v) :
    ∑ v, cutoff D P H v ≤ ∑ e, P e := by
  have hh : ∑ e, H (D.dst e) ≤ ∑ v, H v := by
    rw [← sum_image D.single.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => hH v)
  have he := flow_dot D.src (fun e => P e + H (D.dst e)) (fun _ => 1)
  simp only [one_mul, sum_add_distrib] at he
  simp only [cutoff, sum_sub_distrib, he]
  linarith


omit [Fintype V] in
theorem cutoff_nonneg (D : Tree V E) (P : E → ℝ) (H : V → ℝ)
    (hP : ∀ e, 0 ≤ P e) (hH : ∀ v, 0 ≤ H v)
    (v : V) (he : H v = 0 ∨ ∃ e, D.src e = v ∧ H v = P e + H (D.dst e)) :
    0 ≤ cutoff D P H v := by
  let f (e : E) := if D.src e = v then P e + H (D.dst e) else 0
  have hf (e) (_ : e ∈ univ) : 0 ≤ f e := by
    unfold f
    split
    · exact add_nonneg (hP _) (hH _)
    · exact le_rfl
  change 0 ≤ (∑ e, f e) - H v
  apply sub_nonneg.mpr
  rcases he with hz | ⟨i, hi, he⟩
  · rw [hz]
    exact sum_nonneg hf
  · rw [he]
    simpa [f, hi] using (single_le_sum hf (mem_univ i))

omit [Fintype V] in
theorem cutoff_other (D : Tree V E) (P : E → ℝ) (H : V → ℝ)
    (hP : ∀ e, 0 ≤ P e) (hH : ∀ v, 0 ≤ H v)
    {v : V} {i e : E} (hi : D.src i = v) (hlead : H v = P i + H (D.dst i))
    (he : D.src e = v) (hne : e ≠ i) :
    P e + H (D.dst e) ≤ cutoff D P H v := by
  classical
  let f (a : E) := if D.src a = v then P a + H (D.dst a) else 0
  have hf (a) (_ : a ∈ (univ.erase i)) : 0 ≤ f a := by
    unfold f
    split
    · exact add_nonneg (hP _) (hH _)
    · exact le_rfl
  change _ ≤ (∑ a, f a) - H v
  rw [← add_sum_erase univ f (mem_univ i)]
  have hid : f i = H v := by simp [f, hi, hlead]
  rw [hid, add_sub_cancel_left]
  simpa [f, he] using (single_le_sum hf (show e ∈ univ.erase i by simp [hne]))

/-- Shortening only the height at the apex is safe along a path whenever
the new value still bounds every used first edge. -/
theorem arm_le (D : Tree V E) (P : E → ℝ) (H : V → ℝ)
    (hH : ∀ v, 0 ≤ H v) (hmax : ∀ e, P e + H (D.dst e) ≤ H (D.src e))
    {s t : V} {w : E → ℝ} (ha : arm D s t w) (hw : ∀ e, 0 ≤ w e)
    (J : ℝ) (hJ : 0 ≤ J)
    (hshort : ∀ e, D.src e = s → w e ≠ 0 → P e + H (D.dst e) ≤ J) :
    ∑ e, P e * w e ≤ J := by
  let h (v : V) := if v = s then min (H v) J else H v
  have hle (v) : h v ≤ H v := by unfold h; split; exact min_le_left _ _; exact le_rfl
  have hn : 0 ≤ h t := by unfold h; split; exact le_min (hH t) hJ; exact hH t
  have hs : h s ≤ J := by simp [h]
  calc
    _ ≤ ∑ e, (h (D.src e) - h (D.dst e)) * w e := by
      apply sum_le_sum
      intro e _
      by_cases hw0 : w e = 0
      · simp [hw0]
      refine mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr ?_) (hw e)
      refine le_trans (add_le_add (le_refl _) (hle (D.dst e))) ?_
      unfold h
      split
      next hsrc => exact le_min (hmax e) (hshort e hsrc hw0)
      next => exact hmax e
    _ = _ := along_arm _ ha h
    _ ≤ J := by linarith

end Flow

namespace Arms
variable {V E L : Type*} [Fintype V] [Fintype E] [LinearOrder V]
    {D : Tree V E} (A : Arms D L)

theorem full_profit (p : E → V → ℝ) (l : L) (j : Bool) :
    profit p (A.M l (full j)) = ∑ e, p e (A.birth l) * A.w l j e := by
  simp [profit, M, full, mul_ite]

theorem full_keep_bounds (p : E → V → ℝ) (P : E → ℝ)
    (hP : ∀ e, 0 ≤ P e) (hp : ∀ e v, p e v ≤ P e)
    (l : L) (j : Bool) (J : ℝ) (hJ : ∑ e, P e * A.w l j e ≤ J) :
    profit p (A.M l (full j)) ≤ J ∧ profit p (A.M l (keep j)) ≤ J := by
  constructor
  · rw [A.full_profit]
    exact (sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_right (hp e _) (A.w_nonneg l j e)).trans hJ
  · refine le_trans ?_ hJ
    unfold profit
    apply sum_le_sum
    intro e _
    change (∑ v, p e v * A.active l j e v) ≤ _
    calc
      _ ≤ ∑ v, P e * A.active l j e v :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hp e v) (A.nonneg l j e v)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (A.contained _ _ _) (hP _)

/-- Of the two arms, at least one avoids a longest branch. This bounds
both of its options at their respective times. -/
theorem short_side (p : E → V → ℝ) (P : E → ℝ) (H : V → ℝ)
    (hP : ∀ e, 0 ≤ P e) (hp : ∀ e v, p e v ≤ P e)
    (hH : ∀ v, 0 ≤ H v) (hmax : ∀ e, P e + H (D.dst e) ≤ H (D.src e))
    (hatt : ∀ v, H v = 0 ∨ ∃ e, D.src e = v ∧ H v = P e + H (D.dst e))
    (l : L) :
    ∃ j, profit p (A.M l (full j)) ≤ cutoff D P H (A.birth l) ∧
      profit p (A.M l (keep j)) ≤ cutoff D P H (A.birth l) := by
  have hn := cutoff_nonneg D P H hP hH (A.birth l) (hatt _)
  have pick : ∃ j, ∀ e, D.src e = A.birth l → A.w l j e ≠ 0 →
      P e + H (D.dst e) ≤ cutoff D P H (A.birth l) := by
    rcases hatt (A.birth l) with hz | ⟨i, hi, hlead⟩
    · refine ⟨false, ?_⟩
      intro e he _
      exact (hmax e).trans (by rw [he, hz]; exact hn)
    · obtain ⟨j,hj⟩ : ∃ j, A.w l j i = 0 := by
        rcases A.separate l i hi with h | h
        · exact ⟨false,h⟩
        · exact ⟨true,h⟩
      refine ⟨j, ?_⟩
      intro e he hnz
      exact cutoff_other D P H hP hH hi hlead he (by rintro rfl; exact hnz hj)
  obtain ⟨j,hj⟩ := pick
  exact ⟨j, A.full_keep_bounds p P hP hp l j _
    (arm_le D P H hH hmax (A.path l j) (A.w_nonneg l j) _ hn hj)⟩
end Arms


section Color
variable {V E L : Type*} [Fintype V] [Fintype E] [LinearOrder V]

def heightLeft (J : V → ℝ) (d : V → V → ℝ) (v u : V) :=
  max (J v + d v v - d v u) 0

def green (D : Tree V E) (J : V → ℝ) (d : V → V → ℝ) (e : E) (v : V) :=
  heightLeft J d v (D.src e) - heightLeft J d v (D.dst e)

def orange (D : Tree V E) (J : V → ℝ) (d : V → V → ℝ)
    (p : E → V → ℝ) (e : E) (v : V) := p e v - green D J d e v

omit [Fintype V] [Fintype E] in
theorem green_bounds (D : Tree V E) (p : E → V → ℝ)
    (hp : ∀ e v, 0 ≤ p e v) (J : V → ℝ) (d : V → V → ℝ)
    (hd : ∀ v e, d v (D.dst e) = d v (D.src e) + p e v) (e : E) (v : V) :
    0 ≤ green D J d e v ∧ green D J d e v ≤ p e v := by
  unfold green heightLeft
  rw [hd]
  constructor
  · exact sub_nonneg.mpr (max_le_max (by linarith [hp e v]) le_rfl)
  · apply sub_le_iff_le_add.mpr
    apply max_le
    · linarith [le_max_left (J v + d v v - (d v (D.src e) + p e v)) (0:ℝ)]
    · exact add_nonneg (hp _ _) (le_max_right _ _)

theorem arm_length (D : Tree V E) {s t : V} {w : E → ℝ} (ha : arm D s t w)
    (p : E → ℝ) (d : V → ℝ) (hd : ∀ e, d (D.dst e) = d (D.src e) + p e) :
    (∑ e, p e * w e) = d t - d s := by
  have hh := along_arm _ ha d
  simp only [hd, sub_add_cancel_left, neg_mul, sum_neg_distrib] at hh
  linarith

theorem orange_arm {D : Tree V E} (A : Arms D L)
    (p : E → V → ℝ) (J : V → ℝ) (hJ : ∀ v, 0 ≤ J v) (d : V → V → ℝ)
    (hd : ∀ v e, d v (D.dst e) = d v (D.src e) + p e v)
    (l : L) (j : Bool) :
    profit (orange D J d p) (A.M l (full j)) =
      max (profit p (A.M l (full j)) - J (A.birth l)) 0 := by
  rw [A.full_profit, A.full_profit]
  let v := A.birth l
  have h := arm_length D (A.path l j) (fun e => p e v) (d v) (hd v)
  simp only [orange, sub_mul, sum_sub_distrib]
  unfold green
  rw [along_arm D (A.path l j) (heightLeft J d (A.birth l)), h]
  change d v (A.tip l j) - d v v -
    (heightLeft J d v v - heightLeft J d v (A.tip l j)) = _
  unfold heightLeft
  rw [add_sub_cancel_right, max_eq_left (hJ v)]
  change _ = max (d v (A.tip l j) - d v v - J v) 0
  rcases le_total (J v + d v v - d v (A.tip l j)) 0 with hle|hle
  · rw [max_eq_right hle, max_eq_left (by linarith : 0 ≤ d v (A.tip l j) - d v v - J v)]
    ring
  · rw [max_eq_left hle, max_eq_right (by linarith : d v (A.tip l j) - d v v - J v ≤ 0)]
    ring

/-- Two uses of the best option pay for both retained values and any
orange excesses. The shorter side has no orange part. -/
theorem excess (F U : Bool → ℝ) (J M : ℝ)
    (hf : ∀ j, F j ≤ M) (hu : ∀ j, U j ≤ M)
    (hshort : ∃ j, F j ≤ J ∧ U j ≤ J) :
    U false + U true + (max (F false - J) 0 + max (F true - J) 0) ≤ 2 * M := by
  obtain ⟨j,hfJ,huJ⟩ := hshort
  cases j
  · rw [max_eq_right (sub_nonpos.mpr hfJ), zero_add]
    rcases max_choice (F true - J) 0 with h|h
    · rw [h]; linarith [hf true, hu true]
    · rw [h]; linarith [hu true, hu false]
  · rw [max_eq_right (sub_nonpos.mpr hfJ), add_zero]
    rcases max_choice (F false - J) 0 with h|h
    · rw [h]; linarith [hf false, hu false]
    · rw [h]; linarith [hu true, hu false]
end Color


section Accounting
variable {V E L : Type*} [Fintype V] [Fintype E] [LinearOrder V]
  {D : Tree V E} (A : Arms D L) [Fintype L]

theorem mass_profit (x : L → ℝ) (p : E → V → ℝ) (kind : Bool → Choice) :
    profit p (mass A x kind) =
      ∑ l, x l * (profit p (A.M l (kind false)) + profit p (A.M l (kind true))) := by
  simp only [profit, mass, mul_sum]
  conv_lhs =>
    arg 2
    ext e
    rw [sum_comm]
  rw [sum_comm]
  simp only [mul_add, sum_add_distrib, mul_sum, mul_left_comm]

omit [LinearOrder V] in
theorem profit_mono (p : E → V → ℝ) (hp : ∀ e v, 0 ≤ p e v)
    {b a : E → V → ℝ} (h : ∀ e v, b e v ≤ a e v) :
    profit p b ≤ profit p a :=
  sum_le_sum fun e _ => sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h e v) (hp e v)

theorem green_charge (D : Tree V E) (h : V → V → ℝ)
    (b : E → V → ℝ) (hn : ∀ v u, 0 ≤ h v u)
    (k : ℝ) (hdiv : ∀ v u, flow D.src (fun e => b e v) u - flow D.dst (fun e => b e v) u
        ≤ if u = v then k else 0) :
    profit (fun e v => h v (D.src e) - h v (D.dst e)) b ≤ k * ∑ v, h v v := by
  unfold profit
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun v _ => green_vertex D v k _ (hdiv v) _ (hn v)

omit [LinearOrder V] in
theorem request_split (p G d η : E → V → ℝ) (μ : ℝ) :
    profit p (fun e v => μ * d e v + η e v) =
      μ * profit p d + profit G η + profit (fun e v => p e v - G e v) η := by
  simp only [profit, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro v _
  ring

theorem charges (x : L → ℝ) (μ k : ℝ) (hk : 0 ≤ k)
    (p : E → V → ℝ) (P : E → ℝ) (hp : ∀ e v, 0 ≤ p e v)
    (J : V → ℝ) (hJ : ∀ v, 0 ≤ J v) (hj : ∑ v, J v ≤ ∑ e, P e)
    (d : V → V → ℝ) (hd : ∀ v e, d v (D.dst e) = d v (D.src e) + p e v)
    (b η : E → V → ℝ)
    (hdiv : ∀ v u, flow D.src (fun e => b e v) u - flow D.dst (fun e => b e v) u
        ≤ if u = v then k else 0)
    (hgreen : ∀ e v, η e v ≤ b e v) (horange : ∀ e v, η e v ≤ μ * mass A x full e v) :
    profit p (fun e v => μ * mass A x keep e v + η e v) - k * ∑ e, P e ≤
      μ * profit p (mass A x keep) + μ * profit (orange D J d p) (mass A x full) := by
  have g : profit (green D J d) η ≤ k * ∑ e, P e := by
    refine le_trans (profit_mono _ (fun e v => (green_bounds D p hp J d hd e v).1) hgreen) ?_
    have h := green_charge D (heightLeft J d) b (fun _ _ => le_max_right _ _) k hdiv
    have hh : ∀ v, heightLeft J d v v = J v := fun v => by
      unfold heightLeft
      rw [add_sub_cancel_right, max_eq_left (hJ v)]
    simp only [hh] at h
    exact h.trans (mul_le_mul_of_nonneg_left hj hk)
  have o : profit (orange D J d p) η ≤ μ * profit (orange D J d p) (mass A x full) := by
    refine le_trans (profit_mono _ (fun e v => sub_nonneg.mpr (green_bounds D p hp J d hd e v).2)
      horange) ?_
    simp only [profit, mul_sum, mul_left_comm]
    exact le_rfl
  rw [request_split p (green D J d)]
  unfold orange at o
  unfold orange
  linarith


/-- Any choice maximizing each portion's return pays for the activation
baseline and the cost of the new arms on orange segments. -/
theorem best_response (x : L → ℝ) (hx : ∀ l, 0 ≤ x l) (μ : ℝ) (hμ : 0 ≤ μ)
    (p : E → V → ℝ) (P : E → ℝ) (hP : ∀ e, 0 ≤ P e) (hp : ∀ e v, p e v ≤ P e)
    (H : V → ℝ) (hH : ∀ v, 0 ≤ H v) (hmax : ∀ e, P e + H (D.dst e) ≤ H (D.src e))
    (hatt : ∀ v, H v = 0 ∨ ∃ e, D.src e = v ∧ H v = P e + H (D.dst e))
    (d : V → V → ℝ) (hd : ∀ v e, d v (D.dst e) = d v (D.src e) + p e v) :
    ∃ π : L → Choice, μ * profit p (mass A x keep) +
      μ * profit (orange D (cutoff D P H) d p) (mass A x full) ≤
      ∑ l, 2 * μ * x l * profit p (A.M l (π l)) := by
  have pick (l : L) : ∃ c, ∀ c', profit p (A.M l c') ≤ profit p (A.M l c) := by
    obtain ⟨c, _, hc⟩ := Finset.exists_max_image (univ : Finset Choice)
      (fun c => profit p (A.M l c)) univ_nonempty
    exact ⟨c, fun c' => hc c' (mem_univ _)⟩
  choose π hπ using pick
  refine ⟨π, ?_⟩
  have hJ (v) := cutoff_nonneg D P H hP hH v (hatt v)
  rw [mass_profit, mass_profit, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro l _
  rw [orange_arm A p _ hJ d hd, orange_arm A p _ hJ d hd]
  have h := excess (fun j => profit p (A.M l (full j))) (fun j => profit p (A.M l (keep j)))
    (cutoff D P H (A.birth l)) (profit p (A.M l (π l)))
    (fun j => hπ l (full j)) (fun j => hπ l (keep j))
    (A.short_side p P H hP hp hH hmax hatt l)
  have he := mul_le_mul_of_nonneg_left h (mul_nonneg hμ (hx l))
  linarith

/-- The suffix scheduling theorem. The new mass cap is used on the orange
part. On green segments any dominating flow whose source is at most k works.
The hypotheses do not quantify over prices or over possible allocations. -/
theorem schedule_flow (x : L → ℝ) (hx : ∀ l, 0 ≤ x l) (μ k : ℝ)
    (hμ : 0 ≤ μ) (hk : 0 ≤ k)
    (b η : E → V → ℝ)
    (hdiv : ∀ v u, flow D.src (fun e => b e v) u - flow D.dst (fun e => b e v) u
        ≤ if u = v then k else 0)
    (hgreen : ∀ e v, η e v ≤ b e v) (horange : ∀ e v, η e v ≤ μ * mass A x full e v) :
    ∃ w : L → Choice → ℝ, (∀ l c, 0 ≤ w l c) ∧ (∀ l, ∑ c, w l c = 2 * μ * x l) ∧
      ∀ e v, suffix v (fun t => μ * mass A x keep e t + η e t) - k ≤
        suffix v (load A.M w e) := by
  apply split_of_prices A.M (fun l => 2 * μ * x l)
    (fun l => mul_nonneg (mul_nonneg (by norm_num) hμ) (hx l))
    (fun e v => μ * mass A x keep e v + η e v) k
  intro p P hP hp _
  obtain ⟨H, hH, hmax, hatt⟩ := longest D P
  choose d hd using (fun v => gradients D (fun e => p e v))
  obtain ⟨π, hπ⟩ := best_response A x hx μ hμ p P hP (fun e v => (hp e v).2)
    H hH hmax hatt d hd
  refine ⟨π, le_trans ?_ hπ⟩
  exact charges A x μ k hk p P (fun e v => (hp e v).1) _
    (fun v => cutoff_nonneg D P H hP hH v (hatt v)) (cutoff_sum D P H hH)
    d hd b η hdiv hgreen horange

end Accounting

section Charges
variable {V E L : Type*} [Fintype V] [Fintype E] [LinearOrder V]

omit [Fintype V] in
/-- At stage v all edges below the first edge of any given branch use
the same bonus function. Its domain bound can be larger than the flow. -/
theorem bonus_flow (D : Tree V E) (v : V) (q : E → ℝ) (hq : ∀ e, 0 ≤ q e)
    (hold : ∀ u, u ≠ v → flow D.src q u ≤ flow D.dst q u)
    (f : E → ℝ → ℝ) (m : E → ℝ) (hm : ∀ e, q e ≤ m e)
    (hf : ∀ e, Bonus (f e) (m e))
    (hbranch : ∀ i e, D.src e = D.dst i → D.dst i ≠ v → f e = f i)
    (k : ℝ) (hb : flow D.src (fun e => f e (m e)) v ≤ k) (u : V) :
    flow D.src (fun e => f e (q e)) u - flow D.dst (fun e => f e (q e)) u
      ≤ if u = v then k else 0 := by
  classical
  by_cases hu : u = v
  · subst u
    rw [ite_eq_left rfl]
    have hl := flow_mono D.src (fun e => (hf e).mono (hq e) (hm e) le_rfl) v
    exact (sub_le_self _ (flow_nonneg D.dst _ (fun e => (hf e).nonneg _ (hq e) (hm e)) v)).trans
      (hl.trans hb)
  rw [ite_eq_right hu, sub_nonpos]
  have h := hold u hu
  by_cases hi : ∃ i, D.dst i = u
  · obtain ⟨i,hi⟩ := hi
    rw [entering _ _ hi] at h ⊢
    let s := univ.filter (fun e => D.src e = u)
    have hqsum : (∑ e ∈ s, q e) ≤ q i := by simpa [s, sum_filter, flow] using h
    have hn : 0 ≤ ∑ e ∈ s, q e := sum_nonneg fun e _ => hq e
    calc
      _ = ∑ e ∈ s, f i (q e) := by
        unfold flow
        rw [← sum_filter]
        apply sum_congr rfl
        intro e he
        rw [hbranch i e ((mem_filter.mp he).2.trans hi.symm) (hi ▸ hu)]
      _ ≤ _ := ((hf i).total q hq s (hqsum.trans (hm i))).trans
        ((hf i).mono hn hqsum (hm i))
  · have hin : ∀ e, D.dst e ≠ u := fun e he => hi ⟨e,he⟩
    simp [flow, hin] at h
    refine le_trans ?_ (flow_nonneg D.dst _ (fun e => (hf e).nonneg _ (hq e) (hm e)) u)
    unfold flow
    apply sum_nonpos
    intro e _
    split
    next he =>
      have hq0 : q e ≤ 0 := by
        have hle := single_le_sum (f := fun a => if D.src a = u then q a else 0)
          (fun a _ => by split; exact hq _; exact le_rfl) (mem_univ e)
        simp only [he, ite_true] at hle
        exact hle.trans h
      change f e (q e) ≤ 0
      rw [le_antisymm hq0 (hq _), (hf e).zero]
    next => exact le_rfl


end Charges

section Scheduling
variable {V E L : Type*} [Fintype V] [Fintype E] [LinearOrder V]
    {D : Tree V E} (A : Arms D L) [Fintype L]

/-- **Scheduling lemma**. Given a topologically ordered tree, two nonoverlapping
downward arms per portion, contained activation paths, and an admissible
branch bonus, there is one simultaneous allocation of the prescribed repair
budget. The new mass a is any lower estimate of the full arms born in a cell. -/
theorem schedule (x : L → ℝ) (hx : ∀ l, 0 ≤ x l) (hr : Retained A)
    (μ k : ℝ) (hμ : 0 ≤ μ) (hk : 0 ≤ k)
    (a : E → V → ℝ) (ha : ∀ e v, a e v ≤ mass A x full e v)
    (P : E → V → ℝ → ℝ)
    (hf : ∀ e v, Bonus (P e v) (oldMass A x e v))
    (hbranch : ∀ v i e, D.src e = D.dst i → D.dst i ≠ v → P e v = P i v)
    (hbud : ∀ v, flow D.src (fun e => P e v (oldMass A x e v)) v ≤ k) :
    ∃ w : L → Choice → ℝ, (∀ l c, 0 ≤ w l c) ∧ (∀ l, ∑ c, w l c = 2 * μ * x l) ∧
      ∀ e v, suffix v (fun t => μ * mass A x keep e t +
        min (μ * a e t) (P e t (oldMass A x e t))) - k ≤ suffix v (load A.M w e) := by
  let b := fun e t => P e t (oldMass A x e t)
  refine schedule_flow A x hx μ k hμ hk b (fun e t => min (μ * a e t) (b e t))
    ?_ (fun _ _ => min_le_right _ _) ?_
  · intro v u
    let q := fun e => oldMass A x e v
    exact bonus_flow D v q (fun e => old_nonneg A x hx e v) (old_flow A x hx hr v)
      (fun e => P e v) q (fun _ => le_rfl) (fun e => hf e v) (hbranch v) k (hbud v) u
  · intro e v
    exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left (ha e v) hμ)

/-- Specialization of the scheduling lemma to the elementary linear bonus.
No branch-budget condition remains to be checked. -/
theorem schedule_linear (x : L → ℝ) (hx : ∀ l, 0 ≤ x l) (hr : Retained A)
    (hu : ∀ e, ∑ t, mass A x keep e t ≤ 1)
    (μ k : ℝ) (hμ : 0 ≤ μ) (hk : 0 ≤ k)
    (a : E → V → ℝ) (ha : ∀ e v, a e v ≤ mass A x full e v) :
    ∃ w : L → Choice → ℝ, (∀ l c, 0 ≤ w l c) ∧ (∀ l, ∑ c, w l c = 2 * μ * x l) ∧
      ∀ e v, suffix v (fun t => μ * mass A x keep e t +
        min (μ * a e t) (k * oldMass A x e t)) - k ≤ suffix v (load A.M w e) := by
  refine schedule A x hx hr μ k hμ hk a ha (fun _ _ t => k * t) ?_
    (fun _ _ _ _ _ => rfl) ?_
  · intro e v
    exact ⟨mul_zero _, fun _ hs _ => mul_nonneg hk hs,
      fun s t _ _ _ => (mul_add k s t).symm.le⟩
  · intro v
    have h := mul_le_mul_of_nonneg_left (entering_unit A x hx hr hu v) hk
    simpa [flow, mul_sum, mul_ite] using h

end Scheduling

#print axioms dominate
#print axioms schedule
#print axioms schedule_linear
end WTAP.Price
end
