module

public import Uniform.Frontier.RealTrimBase

@[expose] public section


/-!
Assign a single coupling that meets both arm priorities. The proof
protects two opposing prefix lengths at each placement.
-/
noncomputable section
namespace WTAP.Orders

open Finset

variable {Ω P : Type*}

variable [Fintype Ω] [Fintype P]

theorem front_full {k : Ω → ℕ} {x : Ω → ℝ} (hx : ∀ j, 0 ≤ x j)
    {D : ℝ} {i j : Ω} (hij : k i < k j) (hj : 0 < front k x D j) :
    front k x D i = x i := by
  classical
  have hd : (∑ l ∈ univ.filter (fun l => k l < k j), x l) < D := by
    have h : 0 < max 0 (D - ∑ l ∈ univ.filter (fun l => k l < k j), x l) :=
      lt_of_lt_of_le hj (min_le_right _ _)
    exact sub_pos.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))
  have hi : i ∉ univ.filter (fun l => k l < k i) := by simp
  have hsub : insert i (univ.filter (fun l => k l < k i)) ⊆
      univ.filter (fun l => k l < k j) := by
    intro l hl
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp hl with rfl | hl
    · exact hij
    · exact lt_trans (mem_filter.mp hl).2 hij
  have hh := sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => hx l)
  rw [sum_insert hi] at hh
  exact min_eq_left (le_max_of_le_right (le_sub_iff_add_le.mpr (hh.trans hd.le)))

/-- Number of units protected before interval i in the current target list. -/
def protect (p : P → ℕ) (m : P → ℝ) (s : Finset P) (i : P) : ℝ :=
  ∑ j ∈ s.filter (fun j => p j < p i), m j

omit [Fintype P] in
theorem protect_nonneg (p : P → ℕ) {m : P → ℝ} (hm : ∀ j, 0 ≤ m j)
    (s : Finset P) (i : P) : 0 ≤ protect p m s i :=
  sum_nonneg (fun j _ => hm j)

omit [Fintype P] in
theorem protect_add {p q : P → ℕ} (hp : Function.Injective p)
    (hrev : ∀ j l, q j < q l ↔ p l < p j) (m : P → ℝ)
    {s : Finset P} {i : P} (hi : i ∈ s) :
    protect p m s i + protect q m s i + m i = ∑ j ∈ s, m j := by
  classical
  have heq : s.filter (fun j => ¬ p j < p i) =
      insert i (s.filter (fun j => q j < q i)) := by
    ext j
    simp only [mem_filter, mem_insert, hrev, not_lt]
    constructor
    · rintro ⟨hj, hle⟩
      rcases hle.eq_or_lt with he | hlt
      · exact Or.inl (hp he.symm)
      · exact Or.inr ⟨hj, hlt⟩
    · rintro (rfl | ⟨hj, hlt⟩)
      · exact ⟨hi, le_rfl⟩
      · exact ⟨hj, hlt.le⟩
  have h := sum_filter_add_sum_filter_not s (fun j => p j < p i) m
  rw [heq, sum_insert (by simp)] at h
  unfold protect
  rw [add_assoc, add_comm _ (m i)]
  exact h

/-- Two possibly overlapping protections leave enough space for the next value. -/
private theorem placement {k₁ k₂ : Ω → ℕ}
    (hk₁ : Function.Injective k₁) (hk₂ : Function.Injective k₂)
    {x : Ω → ℝ} (hx : ∀ j, 0 ≤ x j)
    {b c h : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : 0 ≤ h)
    (htotal : b + c + h = ∑ j, x j) :
    ∃ u : Ω → ℝ, (∀ j, 0 ≤ u j) ∧ (∑ j, u j) = h ∧
      (∀ j, front k₁ x b j ≤ x j - u j) ∧ (∀ j, front k₂ x c j ≤ x j - u j) := by
  let a := fun j => max 0 (x j - front k₁ x b j - front k₂ x c j)
  have ha : ∀ j, 0 ≤ a j := fun _ => le_max_left _ _
  have hs : h ≤ ∑ j, a j := by
    have hsum : (∑ j, (x j - front k₁ x b j - front k₂ x c j)) ≤ ∑ j, a j :=
      sum_le_sum (fun _ _ => le_max_right _ _)
    rw [sum_sub_distrib, sum_sub_distrib, total_front hk₁ hx hb (by linarith),
      total_front hk₂ hx hc (by linarith)] at hsum
    linarith
  refine ⟨front k₁ a h, front_nonneg ha, total_front hk₁ ha hh hs, ?_, ?_⟩
  · intro j
    apply le_sub_comm.mp
    refine (front_le k₁ a h j).trans (max_le (sub_nonneg.mpr (front_le _ _ _ _)) ?_)
    exact sub_le_self _ (front_nonneg hx j)
  · intro j
    apply le_sub_comm.mp
    refine (front_le k₁ a h j).trans (max_le (sub_nonneg.mpr (front_le _ _ _ _)) ?_)
    exact sub_le_sub (sub_le_self _ (front_nonneg hx j)) le_rfl

/-- Prefix invariant for a free outcome vector x and pending intervals s.
T A describes the target prefix of length equal to the original length of A. -/
def Inv (k : Ω → ℕ) (T : Finset Ω → P → ℝ)
    (s : Finset P) (x : Ω → ℝ) : Prop :=
  ∀ A, Initial k A → (∑ j ∈ s, T A j) ≤ ∑ o ∈ A, x o

theorem keep_inv [DecidableEq P]
    {k : Ω → ℕ} (hk : Function.Injective k) {p : P → ℕ} (hp : Function.Injective p)
    {m : P → ℝ} (hm : ∀ j, 0 ≤ m j) (D : Finset Ω → ℝ)
    {s : Finset P} {i : P} (hi : i ∈ s)
    {x u : Ω → ℝ} (hx : ∀ o, 0 ≤ x o) (hu : ∀ o, 0 ≤ u o)
    (hus : (∑ o, u o) = m i)
    (hr : ∀ o, front k x (protect p m s i) o ≤ x o - u o)
    (hinv : Inv k (fun A => front p m (D A)) s x) :
    Inv k (fun A => front p m (D A)) (s.erase i) (fun o => x o - u o) := by
  intro A hA
  dsimp only
  have hAinv : (∑ j ∈ s, front p m (D A) j) ≤ ∑ o ∈ A, x o := hinv A hA
  rw [← add_sum_erase s _ hi] at hAinv
  by_cases he : front p m (D A) i = m i
  · have hsub := sum_le_sum_of_subset_of_nonneg
      (subset_univ A) (f := u) (fun o _ _ => hu o)
    rw [sum_sub_distrib]
    linarith
  have hsub : s.filter (fun j => p j < p i) ⊆ s.erase i := by
    intro j hj
    obtain ⟨hj, hlt⟩ := mem_filter.mp hj
    exact mem_erase.mpr ⟨fun hji => ne_of_lt hlt (congrArg p hji), hj⟩
  have hcut : (∑ j ∈ s.erase i, front p m (D A) j) ≤ protect p m s i := by
    unfold protect
    rw [← sum_subset hsub (f := front p m (D A)) (by
      intro j hj hn
      obtain ⟨hne, hj⟩ := mem_erase.mp hj
      have hlt : p i < p j := lt_of_le_of_ne (le_of_not_gt
        (fun h => hn (mem_filter.mpr ⟨hj, h⟩))) (fun h => hne (hp h.symm))
      exact le_antisymm (le_of_not_gt (fun h => he (front_full hm hlt h)))
        (front_nonneg hm j))]
    exact sum_le_sum (fun j _ => front_le _ _ _ _)
  have hres := sum_le_sum (s := A) (fun j _ => hr j)
  rw [sum_front hk hx (protect_nonneg p hm s i) A hA] at hres
  exact le_trans (le_min (by linarith [front_nonneg (k := p) (D := D A) hm i]) hcut) hres

/-- Paying for excess free mass at a lower bound c on all pending test
values turns preservation for superlevel sets into a single induction. -/
def Dom (k : Ω → ℕ) (T : Finset Ω → P → ℝ)
    (s : Finset P) (x : Ω → ℝ) (w : P → ℝ) (Q : Ω → P → ℝ) : Prop :=
  ∀ A, Initial k A → ∀ ψ : ℝ → ℝ, MonotoneOn ψ (Set.range w) →
    ∀ c : ℝ, (∀ j ∈ s, c ≤ ψ (w j)) →
      (∑ j ∈ s, T A j * ψ (w j)) + ((∑ o ∈ A, x o) - ∑ j ∈ s, T A j) * c ≤
        ∑ j ∈ s, (∑ o ∈ A, Q o j) * ψ (w j)

def extend [DecidableEq P] (i : P) (u : Ω → ℝ) (Q : Ω → P → ℝ) (o : Ω) (j : P) :=
  if j = i then u o else Q o j

omit [Fintype P] [Fintype Ω] in
theorem extend_dom [DecidableEq P] {k : Ω → ℕ} {T : Finset Ω → P → ℝ}
    {s : Finset P} {i : P} (hi : i ∈ s) {w : P → ℝ} (hmin : ∀ j ∈ s, w i ≤ w j)
    {x u : Ω → ℝ} {Q : Ω → P → ℝ}
    (hinv : Inv k T s x)
    (hd : Dom k T (s.erase i) (fun o => x o - u o) w Q) :
    Dom k T s x w (extend i u Q) := by
  intro A hA ψ hψ c hc
  have hc' : ∀ j ∈ s.erase i, ψ (w i) ≤ ψ (w j) :=
    fun j hj => hψ ⟨i, rfl⟩ ⟨j, rfl⟩ (hmin j (mem_of_mem_erase hj))
  have hr := hd A hA ψ hψ (ψ (w i)) hc'
  rw [sum_sub_distrib] at hr
  have hgap := mul_le_mul_of_nonneg_left (hc i hi) (sub_nonneg.mpr (hinv A hA))
  rw [← add_sum_erase s (T A) hi] at hgap
  have hh : (∑ j ∈ s.erase i, (∑ o ∈ A, extend i u Q o j) * ψ (w j)) =
      ∑ j ∈ s.erase i, (∑ o ∈ A, Q o j) * ψ (w j) := by
    refine sum_congr rfl fun j hj => ?_
    simp only [extend, ite_eq_right (mem_erase.mp hj).1]
  have ha : (∑ o ∈ A, extend i u Q o i) = ∑ o ∈ A, u o := by simp [extend]
  rw [← add_sum_erase s (fun j => T A j * ψ (w j)) hi, ← add_sum_erase s (T A) hi,
    ← add_sum_erase s (fun j => (∑ o ∈ A, extend i u Q o j) * ψ (w j)) hi, ha, hh]
  linarith only [hr, hgap]

/-- Matrix form of a common assignment. Entry (o,j) is the length of the
piece of outcome o on which the value of interval j is used. -/
structure Coupling (x : Ω → ℝ) (m : P → ℝ) (Q : Ω → P → ℝ) : Prop where
  nonneg : ∀ o j, 0 ≤ Q o j
  rows : ∀ o, ∑ j, Q o j = x o
  cols : ∀ j, ∑ o, Q o j = m j

private theorem assign
    {k₁ k₂ : Ω → ℕ} (hk₁ : Function.Injective k₁) (hk₂ : Function.Injective k₂)
    {p₁ p₂ : P → ℕ} (hp₁ : Function.Injective p₁) (hp₂ : Function.Injective p₂)
    (hrev : ∀ j l, p₂ j < p₂ l ↔ p₁ l < p₁ j)
    {m : P → ℝ} (hm : ∀ j, 0 ≤ m j) (w : P → ℝ) (D : Finset Ω → ℝ)
    (s : Finset P) (x : Ω → ℝ) (hx : ∀ o, 0 ≤ x o) (hs : ∑ j ∈ s, m j = ∑ o, x o)
    (h₁ : Inv k₁ (fun A => front p₁ m (D A)) s x)
    (h₂ : Inv k₂ (fun A => front p₂ m (D A)) s x) :
    ∃ Q : Ω → P → ℝ, (∀ o j, 0 ≤ Q o j) ∧ (∀ o, ∑ j ∈ s, Q o j = x o) ∧
      (∀ j ∈ s, ∑ o, Q o j = m j) ∧
      Dom k₁ (fun A => front p₁ m (D A)) s x w Q ∧
      Dom k₂ (fun A => front p₂ m (D A)) s x w Q := by
  classical
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    rcases eq_empty_or_nonempty s with he | hn
    · subst s
      rw [sum_empty] at hs
      have he : x = fun _ => 0 := by
        funext o
        exact le_antisymm ((single_le_sum (f := x) (fun j _ => hx j) (mem_univ o)).trans
            hs.symm.le) (hx o)
      subst x
      exact ⟨fun _ _ => 0, by simp [Dom]⟩
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image w hn
    obtain ⟨u, hu, hus, hr₁, hr₂⟩ := placement hk₁ hk₂ hx
      (protect_nonneg p₁ hm s i) (protect_nonneg p₂ hm s i) (hm i)
      ((protect_add hp₁ hrev m hi).trans hs)
    have hnext : ∀ o, 0 ≤ x o - u o :=
      fun o => (front_nonneg hx o).trans (hr₁ o)
    have hs' : ∑ j ∈ s.erase i, m j = ∑ o, (x o - u o) := by
      rw [sum_sub_distrib, hus, ← hs]
      exact sum_erase_eq_sub hi
    obtain ⟨Q, hQ, hrows, hcols, hd₁, hd₂⟩ :=
      ih (s.erase i) (erase_ssubset hi) (fun o => x o - u o) hnext hs'
        (keep_inv hk₁ hp₁ hm D hi hx hu hus hr₁ h₁)
        (keep_inv hk₂ hp₂ hm D hi hx hu hus hr₂ h₂)
    refine ⟨extend i u Q, ?_, ?_, ?_, extend_dom hi hmin h₁ hd₁, extend_dom hi hmin h₂ hd₂⟩
    · intro o j
      unfold extend
      split
      · exact hu o
      · exact hQ o j
    · intro o
      have hh : ∑ j ∈ s.erase i, extend i u Q o j = ∑ j ∈ s.erase i, Q o j := by
        refine sum_congr rfl fun j hj => ?_
        simp only [extend, ite_eq_right (mem_erase.mp hj).1]
      rw [← add_sum_erase s _ hi, hh, hrows]
      simp [extend]
    · intro j hj
      by_cases h : j = i
      · subst j
        simp [extend, hus]
      · simp only [extend, ite_eq_right h]
        exact hcols j (mem_erase.mpr ⟨h, hj⟩)

/-- The two sums in (12), written with lengths in place of interval integrals. -/
def Priority (k : Ω → ℕ) (p : P → ℕ) (x : Ω → ℝ)
    (m w : P → ℝ) (Q : Ω → P → ℝ) : Prop :=
  ∀ A, Initial k A → ∀ ψ : ℝ → ℝ, MonotoneOn ψ (Set.range w) →
    (∑ j, front p m (∑ o ∈ A, x o) j * ψ (w j)) ≤
      ∑ j, (∑ o ∈ A, Q o j) * ψ (w j)

omit [Fintype Ω] in
theorem dom_to_priority
    {k : Ω → ℕ} {p : P → ℕ} {x : Ω → ℝ} {m w : P → ℝ} {Q : Ω → P → ℝ}
    (htotal : ∀ A : Finset Ω, (∑ j, front p m (∑ o ∈ A, x o) j) = ∑ o ∈ A, x o)
    (hd : Dom k (fun A => front p m (∑ o ∈ A, x o)) univ x w Q) :
    Priority k p x m w Q := by
  intro A hA ψ hψ
  rcases eq_empty_or_nonempty (univ : Finset P) with he | hn
  · rw [he, sum_empty, sum_empty]
  obtain ⟨i, _, hi⟩ := univ.exists_min_image (fun j => ψ (w j)) hn
  simpa only [htotal, sub_self, zero_mul, add_zero] using hd A hA ψ hψ (ψ (w i)) hi

/-- Lemma 6.1. Any two priority orders admit a single finite assignment
with the target distribution, simultaneously for every initial segment
and every nondecreasing function on the finite range. The profile masses
and outcome masses may be arbitrary nonnegative real numbers of equal total. -/
theorem two_orders {k₁ k₂ : Ω → ℕ}
    (hk₁ : Function.Injective k₁) (hk₂ : Function.Injective k₂)
    {p₁ p₂ : P → ℕ} (hp₁ : Function.Injective p₁) (hp₂ : Function.Injective p₂)
    (hrev : ∀ j l, p₂ j < p₂ l ↔ p₁ l < p₁ j)
    {x : Ω → ℝ} (hx : ∀ o, 0 ≤ x o) {m : P → ℝ} (hm : ∀ j, 0 ≤ m j)
    (hs : ∑ j, m j = ∑ o, x o) (w : P → ℝ) :
    ∃ Q : Ω → P → ℝ, Coupling x m Q ∧
      Priority k₁ p₁ x m w Q ∧ Priority k₂ p₂ x m w Q := by
  have ht : ∀ p : P → ℕ, Function.Injective p → ∀ A : Finset Ω,
      (∑ j, front p m (∑ o ∈ A, x o) j) = ∑ o ∈ A, x o := by
    intro p hp A
    exact total_front hp hm (sum_nonneg fun o _ => hx o)
      ((sum_le_sum_of_subset_of_nonneg (subset_univ A) (f := x) (fun o _ _ => hx o)).trans
        hs.symm.le)
  obtain ⟨Q, hQ, hr, hc, h₁, h₂⟩ :=
    assign hk₁ hk₂ hp₁ hp₂ hrev hm w (fun A => ∑ o ∈ A, x o) univ x hx hs
      (fun A _ => (ht p₁ hp₁ A).le) (fun A _ => (ht p₂ hp₂ A).le)
  exact ⟨Q, ⟨hQ, hr, fun j => hc j (mem_univ _)⟩,
    dom_to_priority (ht p₁ hp₁) h₁, dom_to_priority (ht p₂ hp₂) h₂⟩

#print axioms two_orders
end WTAP.Orders
