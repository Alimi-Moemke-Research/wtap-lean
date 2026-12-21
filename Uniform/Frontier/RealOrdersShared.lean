module

public import Uniform.Frontier.RealOrdersGain
public import Uniform.Frontier.RealOdd

@[expose] public section


/-!
Refine the two-arm couplings and disintegrate over the chosen profiles
to obtain a shared distribution satisfying every edge bound.
-/
noncomputable section
namespace WTAP.Orders

open Finset WTAP.Local
open scoped Classical

variable {Ω P E L : Type} [Fintype Ω] [Fintype P] [Fintype L]

/-! ## Simultaneous refinement

For each old outcome take a product of the conditional distributions
from the individual placements. The product is used only for existence.
In particular it need not have polynomial support. -/

private theorem prod_marginal {r : L → P → ℝ} (hr : ∀ l, ∑ j, r l j = 1)
    (l : L) (φ : P → ℝ) :
    (∑ v : L → P, (∏ t, r t (v t)) * φ (v l)) = ∑ j, r l j * φ j := by
  let f := fun (t : L) (j : P) => r t j * (if l = t then φ j else 1)
  have he : (∑ v : L → P, (∏ t, r t (v t)) * φ (v l)) =
      ∑ v : L → P, ∏ t, f t (v t) := by
    refine sum_congr rfl fun v _ => ?_
    unfold f
    rw [prod_mul_distrib, Fintype.prod_ite_eq l (fun t => φ (v t))]
  rw [he, ← Fintype.prod_sum f, prod_eq_single_of_mem l (mem_univ _)]
  · simp [f]
  · intro b _ hbl
    simp [f, Ne.symm hbl, hr]

/-- Jointly refine finite couplings and preserve all one-coordinate laws. -/
theorem refine_couplings {z : Ω → ℝ} {m : L → P → ℝ} {Q : L → Ω → P → ℝ}
    (hz : ∀ o, 0 ≤ z o) (hm : ∀ l j, 0 ≤ m l j)
    (hs : ∀ l, ∑ j, m l j = 1) (hQ : ∀ l, Coupling z (m l) (Q l)) :
    ∃ r : Ω → (L → P) → ℝ,
      (∀ o v, 0 ≤ r o v) ∧ (∀ o, ∑ v, r o v = 1) ∧
      ∀ o l (φ : P → ℝ), z o * (∑ v, r o v * φ (v l)) = ∑ j, Q l o j * φ j := by
  let f := fun o l j => if z o = 0 then m l j else Q l o j / z o
  have hf : ∀ o l j, 0 ≤ f o l j := by
    intro o l j
    unfold f
    split
    · exact hm l j
    · exact div_nonneg ((hQ l).nonneg o j) (hz o)
  have hsum : ∀ o l, ∑ j, f o l j = 1 := by
    intro o l
    by_cases h : z o = 0
    · simp [f, h, hs]
    · simp only [f, ite_eq_right h, div_eq_mul_inv, ← sum_mul, (hQ l).rows,
        mul_inv_cancel₀ h]
  refine ⟨fun o v => ∏ l, f o l (v l), fun o v => prod_nonneg (fun l _ => hf o l (v l)),
    ?_, ?_⟩
  · intro o
    rw [← Fintype.prod_sum (f o)]
    simp [hsum]
  · intro o l φ
    rw [prod_marginal (hsum o), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc]
    congr 1
    unfold f
    split
    · next h =>
        have hj := single_le_sum (f := Q l o)
          (fun t _ => (hQ l).nonneg o t) (mem_univ j)
        rw [(hQ l).rows, h] at hj
        rw [h, zero_mul]
        exact le_antisymm ((hQ l).nonneg o j) hj
    · next h => exact mul_div_cancel₀ _ h

private def mixture {X : Type} (z : Ω → ℝ) (hz : ∀ o, 0 ≤ z o) (ht : ∑ o, z o = 1)
    (F : Ω → WTAP.Local.Law X) : WTAP.Local.Law X where
  ι := Σ o, (F o).ι
  mass i := z i.1 * (F i.1).mass i.2
  out i := (F i.1).out i.2
  nonneg i := mul_nonneg (hz _) ((F i.1).nonneg _)
  total := by
    rw [Fintype.sum_sigma]
    simp only [← mul_sum, WTAP.Local.Law.total, mul_one, ht]

private theorem mixture_avg {X : Type} (z : Ω → ℝ) (hz : ∀ o, 0 ≤ z o) (ht : ∑ o, z o = 1)
    (F : Ω → WTAP.Local.Law X) (φ : X → ℝ) :
    (mixture z hz ht F).avg φ = ∑ o, z o * (F o).avg φ := by
  unfold WTAP.Local.Law.avg mixture
  dsimp only
  rw [Fintype.sum_sigma]
  simp only [mul_assoc, mul_sum]

private theorem disintegrate {V X : Type} [Fintype V] {z : Ω → ℝ}
    (hz : ∀ o, 0 ≤ z o) (ht : ∑ o, z o = 1)
    {r : Ω → V → ℝ} (hr : ∀ o v, 0 ≤ r o v) (hs : ∀ o, ∑ v, r o v = 1)
    (F : Ω → V → WTAP.Local.Law X) :
    ∃ D : WTAP.Local.Law (Ω × X),
      (∀ φ : Ω → ℝ, D.avg (fun u => φ u.1) = ∑ o, z o * φ o) ∧
      ∀ (A : Finset Ω) (B : X → Prop),
        D.prob (fun u => u.1 ∈ A ∧ B u.2) =
          ∑ o ∈ A, z o * ∑ v, r o v * (F o v).prob B := by
  let G := fun o => mixture (r o) (hr o) (hs o)
    (fun v => (F o v).map (fun S => (o, S)))
  refine ⟨mixture z hz ht G, ?_, ?_⟩
  · intro φ
    rw [mixture_avg]
    refine sum_congr rfl fun o _ => ?_
    unfold G
    rw [mixture_avg]
    simp only [WTAP.Local.Law.avg_map, WTAP.Local.Law.avg_const, ← sum_mul, hs, one_mul]
  · intro A B
    rw [WTAP.Local.Law.prob, mixture_avg]
    rw [← sum_subset (subset_univ A) (by
      intro o _ ho
      unfold G
      rw [mixture_avg]
      simp [ho])]
    refine sum_congr rfl fun o ho => ?_
    unfold G
    rw [mixture_avg]
    simp only [WTAP.Local.Law.avg_map, ho, true_and, WTAP.Local.Law.prob]

private theorem marginal_mean {z : Ω → ℝ} {m : P → ℝ} {Q : Ω → P → ℝ}
    {r : Ω → (L → P) → ℝ} (l : L) (hq : Coupling z m Q)
    (hjoint : ∀ o (φ : P → ℝ), z o * (∑ v, r o v * φ (v l)) = ∑ j, Q o j * φ j)
    (φ : P → ℝ) :
    (∑ o, z o * (∑ v, r o v * φ (v l))) = ∑ j, m j * φ j := by
  simp only [hjoint]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← sum_mul, hq.cols]

omit [Fintype Ω] in
private theorem marginal_gain {z : Ω → ℝ} {m w : P → ℝ} {Q : Ω → P → ℝ}
    {r : Ω → (L → P) → ℝ} (l : L)
    (hjoint : ∀ o (φ : P → ℝ), z o * (∑ v, r o v * φ (v l)) = ∑ j, Q o j * φ j)
    {k : Ω → ℕ} {p : P → ℕ} (hpri : Priority k p z m w Q)
    {A : Finset Ω} (hA : Initial k A) {a : ℝ} (ha : 0 ≤ a) :
    gain p m w a (∑ o ∈ A, z o) ≤
      ∑ o ∈ A, z o * ∑ v, r o v * response (a * w (v l)) := by
  refine le_trans (hpri A hA (fun t => response (a*t))
    (fun _ _ _ _ h => response_mono (mul_le_mul_of_nonneg_left h ha))) ?_
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun o _ => ?_
  exact (hjoint o (fun j => response (a * w j))).symm.le


omit [Fintype Ω] in
private theorem average_bound {V : Type} [Fintype V] {z : Ω → ℝ}
    (hz : ∀ o, 0 ≤ z o) {r : Ω → V → ℝ} (hr : ∀ o v, 0 ≤ r o v) (A : Finset Ω)
    {b : L → ℝ} (hb : ∀ l, 0 ≤ b l) (ha : 0 < ∑ l, b l)
    {G : ℝ} (u : L → Ω → V → ℝ) (t : Ω → V → ℝ)
    (hu : ∀ l, 0 < b l → G ≤ ∑ o ∈ A, z o * ∑ v, r o v * u l o v)
    (ht : ∀ o v, ∑ l, b l * u l o v ≤ (∑ l, b l) * t o v) :
    G ≤ ∑ o ∈ A, z o * ∑ v, r o v * t o v := by
  let a := ∑ l, b l
  apply le_of_mul_le_mul_left _ ha
  calc
    _ = ∑ l, b l * G := sum_mul _ _ _
    _ ≤ ∑ l, b l * (∑ o ∈ A, z o * ∑ v, r o v * u l o v) := by
      refine sum_le_sum fun l _ => ?_
      rcases (hb l).eq_or_lt with he | hp
      · rw [← he, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hu l hp) (hb l)
    _ = ∑ o ∈ A, z o * ∑ v, r o v * (∑ l, b l * u l o v) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun o _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun l _ => by ring
    _ ≤ ∑ o ∈ A, z o * ∑ v, r o v * (a * t o v) := by
      exact sum_le_sum fun o _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (ht o v) (hr o v)) (hz o)
    _ = a * (∑ o ∈ A, z o * ∑ v, r o v * t o v) := by
      simp only [mul_sum]
      exact sum_congr rfl fun o _ => sum_congr rfl fun v _ => by ring

variable [DecidableEq E]

theorem weighted_hit (paths : L → Finset E) (e : E)
    {b x v : L → ℝ} (hb : ∀ l, 0 ≤ b l)
    (hbx : ∀ l, b l ≤ if e ∈ paths l then x l else 0)
    (hv : ∀ l, 0 ≤ v l)
    {t : ℝ} (ht : response (WTAP.Local.load paths (fun l => x l * v l) e) ≤ t) :
    (∑ l, b l * response ((∑ z, b z) * v l)) ≤ (∑ l, b l) * t := by
  refine le_trans (response_jensen (v := v) hb)
    (mul_le_mul_of_nonneg_left (le_trans (response_mono ?_) ht)
      (sum_nonneg fun l _ => hb l))
  unfold WTAP.Local.load
  apply sum_le_sum
  intro l _
  have h := mul_le_mul_of_nonneg_right (hbx l) (hv l)
  rw [ite_mul, zero_mul] at h
  exact h


/-- The uniform guarantee of a single law across edges, missing sets and
retained portions. The vector b gives the retained mass on the edge.
Taking G to be the minimum gain of the participating profiles gives the
statement of Lemma 6.2. With no retained mass the required gain is zero. -/
def Shared (paths : L → Finset E) (x : L → ℝ) (z : Ω → ℝ)
    (k₁ k₂ : L → Ω → ℕ) (p₁ p₂ : L → P → ℕ)
    (m w : L → P → ℝ) (D : WTAP.Local.Law (Ω × Finset L)) : Prop :=
  ∀ (e : E) (A : Finset Ω) (b : L → ℝ) (G : ℝ),
    (∀ l, 0 ≤ b l) →
    (∀ l, b l ≤ if e ∈ paths l then x l else 0) →
    ((∑ l, b l) = 0 → G ≤ 0) →
    (∀ l, 0 < b l →
      (Initial (k₁ l) A ∧ G ≤ gain (p₁ l) (m l) (w l) (∑ t, b t) (∑ o ∈ A, z o)) ∨
      (Initial (k₂ l) A ∧ G ≤ gain (p₂ l) (m l) (w l) (∑ t, b t) (∑ o ∈ A, z o))) →
    G ≤ D.prob (fun u => u.1 ∈ A ∧ Hits paths u.2 e)

/-- Lemma 6.2. The only external polyhedral hypothesis is precisely the
one passed to the common-apex lemma. Repeated original outcomes may be
represented by distinct indices. The old law is preserved, the marginal
budgets hold, and the same law achieves the gains on all edges. -/
theorem sharedChoice [Fintype E]
    (paths : L → Finset E) (hI : OddIntegral (augment paths))
    {x : L → ℝ} (hx : ∀ l, 0 ≤ x l)
    {z : Ω → ℝ} (hz : ∀ o, 0 ≤ z o) (ht : ∑ o, z o = 1)
    {k₁ k₂ : L → Ω → ℕ}
    (hk₁ : ∀ l, Function.Injective (k₁ l)) (hk₂ : ∀ l, Function.Injective (k₂ l))
    {p₁ p₂ : L → P → ℕ}
    (hp₁ : ∀ l, Function.Injective (p₁ l)) (hp₂ : ∀ l, Function.Injective (p₂ l))
    (hrev : ∀ l i j, p₂ l i < p₂ l j ↔ p₁ l j < p₁ l i)
    {m w : L → P → ℝ} (hm : ∀ l j, 0 ≤ m l j) (hs : ∀ l, ∑ j, m l j = 1)
    (hw : ∀ l j, 0 ≤ w l j) {g : ℝ}
    (hbudget : ∀ l, (∑ j, m l j * w l j) ≤ g) :
    ∃ D : WTAP.Local.Law (Ω × Finset L),
      (∀ φ : Ω → ℝ, D.avg (fun u => φ u.1) = ∑ o, z o * φ o) ∧
      (∀ l, D.prob (fun u => l ∈ u.2) ≤ g * x l) ∧
      Shared paths x z k₁ k₂ p₁ p₂ m w D := by
  have he := fun l => two_orders (hk₁ l) (hk₂ l) (hp₁ l) (hp₂ l)
    (hrev l) hz (hm l) ((hs l).trans ht.symm) (w l)
  choose Q hQ h₁ h₂ using he
  obtain ⟨r, hr, hsum, hj⟩ := refine_couplings hz hm hs hQ
  let y := fun (v : L → P) l => x l * w l (v l)
  have hy : ∀ v l, 0 ≤ y v l := fun v l => mul_nonneg (hx l) (hw l (v l))
  choose F hf hhit using fun v => commonApex paths hI (hy v)
  obtain ⟨D, hold, hprob⟩ := disintegrate hz ht hr hsum (fun _ => F)
  refine ⟨D, hold, ?_, ?_⟩
  · intro l
    have hu := hprob univ (fun S => l ∈ S)
    simp only [mem_univ, true_and] at hu
    rw [hu]
    calc
      _ ≤ ∑ o, z o * ∑ v, r o v * (x l * w l (v l)) :=
        sum_le_sum fun o _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hf v l) (hr o v)) (hz o)
      _ = ∑ j, m l j * (x l * w l j) :=
        marginal_mean l (hQ l) (fun o => hj o l) (fun j => x l * w l j)
      _ = (∑ j, m l j * w l j) * x l := by
        rw [sum_mul]
        exact sum_congr rfl fun j _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hbudget l) (hx l)
  · intro e A b G hb hbx hzero hG
    rcases (sum_nonneg (s := univ) (fun l _ => hb l)).eq_or_lt with h | ha
    · exact (hzero h.symm).trans (D.prob_nonneg _)
    rw [hprob A (fun S => Hits paths S e)]
    refine average_bound hz hr A hb ha
      (fun l _ v => response ((∑ t, b t) * w l (v l)))
      (fun _ v => (F v).prob (fun S => Hits paths S e)) ?_ ?_
    · intro l hl
      rcases hG l hl with ⟨hA, h'⟩ | ⟨hA, h'⟩
      · exact le_trans h' (marginal_gain l (fun o => hj o l) (h₁ l) hA ha.le)
      · exact le_trans h' (marginal_gain l (fun o => hj o l) (h₂ l) hA ha.le)
    · intro _ v
      exact weighted_hit paths e hb hbx (fun l => hw l (v l)) (hhit v e)

end WTAP.Orders
end

#print axioms WTAP.Orders.sharedChoice
