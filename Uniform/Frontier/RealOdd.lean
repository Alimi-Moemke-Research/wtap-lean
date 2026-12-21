module

public import Uniform.Frontier.RealOddCore

@[expose] public section


/-!
Complete a fractional demand by singleton paths, then project a law
of covers back to the original labels and bound every hit probability.
-/
noncomputable section
namespace WTAP.Local
open Finset
open scoped Classical
variable {E L : Type} [DecidableEq E] [Fintype L]

theorem load_complete [Fintype E] (P : L → Finset E) (y : L → ℝ) (e : E) :
    load (augment P) (complete P y) e = load P y e + (1 - response (load P y e)) := by
  rw [load, Fintype.sum_sum_type]
  simp [augment, complete, load]
  apply sum_congr rfl
  intro l _
  by_cases h : e ∈ P l <;> simp [h]

theorem crossing_complete [Fintype E] (P : L → Finset E) (y : L → ℝ) (B : Finset E) :
    crossing (augment P) (complete P y) B =
      crossing P y B + ∑ e ∈ B, (1 - response (load P y e)) := by
  rw [crossing, Fintype.sum_sum_type]
  change crossing P y B + (∑ e : E, if Odd (({e} ∩ B : Finset E).card)
    then 1 - response (load P y e) else 0) = _
  congr 1
  rw [← Finset.sum_filter]
  have hB : univ.filter (fun e => Odd (({e} ∩ B : Finset E).card)) = B := by
    ext e
    simp only [mem_filter, mem_univ, true_and, inter_comm]
    by_cases h : e ∈ B
    · simp [h]
    · simp [inter_singleton_of_notMem h, h]
  rw [hB]

/-- The odd-cut check works for *any* incidence matrix. The restriction on columns
    enters only when invoking the integrality theorem. -/
theorem complete_feasible [Fintype E] (P : L → Finset E) {y : L → ℝ} (hy : ∀ l, 0 ≤ y l) :
    OddFeasible (augment P) (complete P y) := by
  constructor
  · rintro (l | e)
    · exact hy l
    · exact sub_nonneg.mpr (response_le_one _)
  · intro e
    rw [load_complete]
    linarith [response_le_input (load P y e)]
  · intro B hB
    by_cases h : B.card = 1
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h
      rw [crossing_singleton, sum_singleton, load_complete]
      linarith [response_le_input (load P y e)]
    have hc : 3 ≤ B.card := by obtain ⟨k,hk⟩ := hB; omega
    rw [crossing_complete, add_assoc, ← Finset.sum_add_distrib]
    apply le_add_of_nonneg_of_le (crossing_nonneg P hy B)
    calc
      (1 : ℝ) ≤ ∑ _ ∈ B, (1 / 3 : ℝ) := by
        have hcast : 3 ≤ (B.card : ℝ) := by exact_mod_cast hc
        rw [sum_const, nsmul_eq_mul]
        linarith
      _ ≤ _ := by
        apply sum_le_sum
        intro e _
        rw [load_complete]
        linarith [response_le_middle (load P y e)]

/-- Delete temporary labels. -/
def project (S : Finset (L ⊕ E)) : Finset L :=
  univ.filter (fun l => Sum.inl l ∈ S)

@[simp] theorem mem_project {S : Finset (L ⊕ E)} {l : L} :
    l ∈ project S ↔ Sum.inl l ∈ S := by simp [project]

theorem hits_or_temporary {P : L → Finset E} {S : Finset (L ⊕ E)} {e : E}
    (h : Hits (augment P) S e) : Hits P (project S) e ∨ Sum.inr e ∈ S := by
  obtain ⟨l | a, hl, hc⟩ := h
  · exact Or.inl ⟨l, mem_project.mpr hl, hc⟩
  · have ea : e = a := Finset.mem_singleton.mp hc
    exact Or.inr (ea.symm ▸ hl)

theorem erase_multiplicities {P : L → Finset E} (hI : OddIntegral P)
    {x : L → ℝ} (hx : OddFeasible P x) :
    ∃ D : Law (Finset L), (∀ i e, Hits P (D.out i) e) ∧
      ∀ l, D.prob (fun S => l ∈ S) ≤ x l := by
  obtain ⟨D,hd,hm⟩ := hI x hx
  refine ⟨D.map supp, hd, ?_⟩
  intro l
  rw [Law.prob_map, ← hm l]
  apply Law.avg_mono
  intro i
  by_cases h : 0 < D.out i l
  · rw [bit_of_true (mem_supp.mpr h)]
    exact_mod_cast h
  · rw [bit_of_false (mt mem_supp.mp h)]
    exact Nat.cast_nonneg _

/-- Deleting temporary links from a distribution of augmented covers loses no more
    than the designated failure probability for each edge. -/
theorem project_cover [Fintype E] (P : L → Finset E) (y : L → ℝ) (D : Law (Finset (L ⊕ E)))
    (hcover : ∀ i e, Hits (augment P) (D.out i) e)
    (hbound : ∀ l, D.prob (fun S => l ∈ S) ≤ complete P y l) :
    (∀ l, (D.map project).prob (fun S => l ∈ S) ≤ y l) ∧
    ∀ e, response (load P y e) ≤ (D.map project).prob (fun S => Hits P S e) := by
  constructor
  · intro l
    simp only [Law.prob_map, mem_project]
    exact hbound (Sum.inl l)
  · intro e
    rw [Law.prob_map]
    have h : 1 ≤ D.prob (fun S => Hits P (project S) e) +
        D.prob (fun S => Sum.inr e ∈ S) := by
      unfold Law.prob
      rw [← Law.avg_add, ← D.avg_const 1]
      apply D.avg_mono
      intro i
      rcases hits_or_temporary (hcover i e) with h | h
      · rw [bit_of_true h]
        exact le_add_of_nonneg_right (bit_nonneg _)
      · rw [bit_of_true h]
        exact le_add_of_nonneg_left (bit_nonneg _)
    have ht : D.prob (fun S => Sum.inr e ∈ S) ≤ 1 - response (load P y e) :=
      hbound (Sum.inr e)
    linarith

/-- Lemma 5.1. The input offers need only be nonnegative. The integrality
    hypothesis concerns the extended path family as a whole. -/
theorem commonApex [Fintype E] (P : L → Finset E) (hI : OddIntegral (augment P))
    {y : L → ℝ} (hy : ∀ l, 0 ≤ y l) :
    ∃ D : Law (Finset L), (∀ l, D.prob (fun S => l ∈ S) ≤ y l) ∧
      ∀ e, response (load P y e) ≤ D.prob (fun S => Hits P S e) := by
  obtain ⟨D, hc, hb⟩ := erase_multiplicities hI (complete_feasible P hy)
  exact ⟨D.map project, project_cover P y D hc hb⟩

/-- Weighted Jensen inequality for the response, in the unnormalized form of
    Lemma 6.2. The zero-mass case needs no special handling. -/
theorem response_jensen {x v : L → ℝ} (hx : ∀ l, 0 ≤ x l) :
    (∑ l, x l * response ((∑ z, x z) * v l)) ≤
      (∑ z, x z) * response (∑ l, x l * v l) := by
  let a := ∑ z, x z
  have ha : 0 ≤ a := sum_nonneg fun i _ => hx i
  unfold response
  rw [mul_min_of_nonneg _ _ ha, mul_min_of_nonneg _ _ ha]
  refine le_min ?_ (le_min ?_ ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro l _
    rw [mul_left_comm a]
    exact mul_le_mul_of_nonneg_left (response_le_input _) (hx l)
  · calc
      _ ≤ ∑ l, x l * (1 / 3 + (a * v l) / 2) :=
        sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (response_le_middle _) (hx l)
      _ = ∑ l, (x l * (1 / 3) + a * (x l * v l) * (1 / 2)) := by
        apply sum_congr rfl
        intro l _
        ring
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum]
        dsimp [a]
        ring
  · rw [mul_one]
    exact sum_le_sum fun l _ =>
      (mul_le_mul_of_nonneg_left (response_le_one _) (hx l)).trans (mul_one _).le

#print axioms complete_feasible
#print axioms commonApex
end WTAP.Local
