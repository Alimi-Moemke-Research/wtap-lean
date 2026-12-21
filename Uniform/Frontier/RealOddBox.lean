module

public import Uniform.Frontier.RealOdd

@[expose] public section

noncomputable section
namespace WTAP.Local
open Finset
open scoped Classical
variable {E L : Type} [DecidableEq E] [Fintype L]

/-! Characterizing the odd-cut polytope intersected with the unit box. -/

private theorem interpolation_weight {u v : ℝ} (hu : u ≤ v) (hv : v ≤ 1) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ (1-p)*u + p*1 = v := by
  rcases hu.eq_or_lt with h | h
  · exact ⟨0, le_rfl, zero_le_one, by simpa using h⟩
  have hpos : 0 < 1-u := by linarith
  refine ⟨(v-u)/(1-u), div_nonneg (sub_nonneg.mpr hu) hpos.le,
    (div_le_one hpos).mpr (by linarith), ?_⟩
  have hm := div_mul_cancel₀ (v-u) hpos.ne'
  linarith


/-- Adding missing labels can raise all marginals to their prescribed values
    without leaving an upward-closed family of feasible sets. -/
theorem raise_marginals (Q : Finset L → Prop)
    (hQ : ∀ S T, S ⊆ T → Q S → Q T) (D : Law (Finset L))
    (hD : ∀ i, Q (D.out i)) {x : L → ℝ} (hcap : ∀ l, x l ≤ 1)
    (hb : ∀ l, D.prob (fun S => l ∈ S) ≤ x l) :
    ∃ F : Law (Finset L), (∀ i, Q (F.out i)) ∧ ∀ l, F.prob (fun S => l ∈ S) = x l := by
  suffices h : ∀ K : Finset L, ∃ F : Law (Finset L), (∀ i, Q (F.out i)) ∧
      ∀ l, F.prob (fun S => l ∈ S) = if l ∈ K then x l else D.prob (fun S => l ∈ S) by
    obtain ⟨F, hF, hprob⟩ := h univ
    exact ⟨F, hF, fun l => by simpa using hprob l⟩
  intro K
  induction K using Finset.induction_on with
  | empty => exact ⟨D, hD, by simp⟩
  | @insert l K hl ih =>
    obtain ⟨F, hF, hprob⟩ := ih
    have hu : F.prob (fun S => l ∈ S) ≤ x l := by
      rw [hprob, ite_eq_right hl]
      exact hb l
    obtain ⟨p,hp,hp',heq⟩ := interpolation_weight hu (hcap l)
    let G := F.map (insert l)
    have hG : ∀ i, Q (G.out i) := by
      intro i
      exact hQ _ _ (subset_insert l (F.out i)) (hF i)
    refine ⟨F.mix G p hp hp', Law.forall_mix hF hG, ?_⟩
    intro k
    rw [Law.prob_mix]
    by_cases h : k = l
    · subst k
      have h1 : G.prob (fun S => l ∈ S) = 1 := by
        simp [G, Law.prob]
      rw [h1, ite_eq_left (mem_insert_self _ _)]
      exact heq
    · have hsame : G.prob (fun S => k ∈ S) = F.prob (fun S => k ∈ S) := by
        simp [G, h]
      simp only [hsame, hprob, mem_insert, or_iff_right h]
      ring

/-- The box reduction of Section 9. Even if x is unbounded, the capped vector
    is in the convex hull of incidence vectors of covers. -/
theorem box_decomposition {P : L → Finset E} (hI : OddIntegral P)
    {x : L → ℝ} (hx : OddFeasible P x) :
    ∃ D : Law (Finset L), (∀ i e, Hits P (D.out i) e) ∧
      ∀ l, D.prob (fun S => l ∈ S) = min 1 (x l) := by
  obtain ⟨D, hD, hbound⟩ := erase_multiplicities hI hx
  refine raise_marginals (fun S => ∀ e, Hits P S e) ?_ D hD
    (fun l => min_le_left _ _) (fun l => le_min (D.prob_le_one _) (hbound l))
  intro S T hST hs e
  obtain ⟨l,hl,he⟩ := hs e
  exact ⟨l,hST hl,he⟩

/-! ## Validity of odd cuts and the reverse direction of the box reduction -/

private theorem bits_card (S : Finset L) (A : L → Prop) [DecidablePred A] :
    (∑ l, if A l then bit (l ∈ S) else 0) = ((S.filter A).card : ℝ) := by
  rw [← Finset.sum_boole A]
  have h : S = univ.filter (fun l => l ∈ S) := by ext; simp
  conv_rhs => rw [h, sum_filter]
  apply sum_congr rfl
  intro l _
  by_cases hm : l ∈ S <;> simp [hm]

/-- Number of selected labels covering the edge. -/
def degree (P : L → Finset E) (S : Finset L) (e : E) :=
  (S.filter fun l => e ∈ P l).card

omit [Fintype L] in
theorem degree_pos {P : L → Finset E} {S : Finset L} {e : E} (h : Hits P S e) :
    1 ≤ degree P S e := by
  obtain ⟨l,hl,he⟩ := h
  exact card_pos.mpr ⟨l, mem_filter.mpr ⟨hl,he⟩⟩

omit [Fintype L] in
theorem traversals (P : L → Finset E) (S : Finset L) (B : Finset E) :
    ∑ e ∈ B, degree P S e = ∑ l ∈ S, (P l ∩ B).card := by
  simp only [degree, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  have h : P l ∩ B = B.filter (fun e => e ∈ P l) := by ext; simp [and_comm]
  rw [h, card_filter]

omit [Fintype L] in
private theorem even_all (S : Finset L) (k : L → ℕ) (h : ∀ l ∈ S, Even (k l)) :
    Even (∑ l ∈ S, k l) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert l S hl ih =>
    rw [sum_insert hl]
    exact (h l (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

omit [Fintype L] in
theorem odd_count {P : L → Finset E} {S : Finset L} (hS : ∀ e, Hits P S e)
    (B : Finset E) (hB : Odd B.card) :
    1 + B.card ≤ (S.filter fun l => Odd ((P l ∩ B).card)).card + ∑ e ∈ B, degree P S e := by
  have lower : B.card ≤ ∑ e ∈ B, degree P S e := by
    calc
      B.card = ∑ _ ∈ B, 1 := by simp
      _ ≤ _ := sum_le_sum fun e _ => degree_pos (hS e)
  rcases lower.eq_or_lt with h | h
  · have htrav := h.trans (traversals P S B)
    have hcross : ∃ l ∈ S, Odd ((P l ∩ B).card) := by
      by_contra hn
      have hev : Even (∑ l ∈ S, (P l ∩ B).card) :=
        even_all S _ fun l hl => Nat.not_odd_iff_even.mp fun hodd => hn ⟨l,hl,hodd⟩
      exact Nat.not_even_iff_odd.mpr hB (htrav.symm ▸ hev)
    obtain ⟨l, hl, hodd⟩ := hcross
    exact Nat.add_le_add (card_pos.mpr ⟨l, mem_filter.mpr ⟨hl,hodd⟩⟩) h.le
  · omega

/-- Every cover satisfies the odd cuts, with no restriction on the column geometry. -/
theorem cover_feasible {P : L → Finset E} {S : Finset L} (hS : ∀ e, Hits P S e) :
    OddFeasible P (fun l => bit (l ∈ S)) := by
  have hload (e : E) :
      load P (fun l => bit (l ∈ S)) e = (degree P S e : ℝ) :=
    bits_card S (fun l => e ∈ P l)
  constructor
  · exact fun _ => bit_nonneg _
  · intro e
    rw [hload]
    exact_mod_cast degree_pos (hS e)
  · intro B hB
    have hc : crossing P (fun l => bit (l ∈ S)) B =
        ((S.filter fun l => Odd ((P l ∩ B).card)).card : ℝ) :=
      bits_card S (fun l => Odd ((P l ∩ B).card))
    rw [hc, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hload]
    rw [← Nat.cast_sum]
    have hn : (1 : ℝ) + B.card ≤
        (S.filter fun l => Odd ((P l ∩ B).card)).card + ((∑ e ∈ B, degree P S e : ℕ) : ℝ) :=
      by exact_mod_cast odd_count hS B hB
    linarith

/-- Every convex combination of feasible fractional covers is feasible. -/
theorem mixture_feasible {P : L → Finset E} {X : Type} (D : Law X) (z : X → L → ℝ)
    (hz : ∀ i, OddFeasible P (z (D.out i))) :
    OddFeasible P (fun l => D.avg (fun s => z s l)) := by
  have hrow (A : L → Prop) [DecidablePred A] :
      (∑ l, if A l then D.avg (fun s => z s l) else 0) =
      D.avg (fun s => ∑ l, if A l then z s l else 0) := by
    rw [D.avg_sum]
    apply sum_congr rfl
    intro l _
    by_cases h : A l <;> simp [h]
  have hload (e : E) : load P (fun l => D.avg (fun s => z s l)) e =
      D.avg (fun s => load P (z s) e) := hrow (fun l => e ∈ P l)
  constructor
  · intro l
    exact (D.avg_const 0).symm.le.trans (D.avg_mono fun i => (hz i).nonneg l)
  · intro e
    rw [hload]
    exact (D.avg_const 1).symm.le.trans (D.avg_mono fun i => (hz i).cover e)
  · intro B hB
    have hc : crossing P (fun l => D.avg (fun s => z s l)) B =
        D.avg (fun s => crossing P (z s) B) := hrow (fun l => Odd ((P l ∩ B).card))
    have h := (D.avg_const 1).symm.le.trans
      (D.avg_mono (g := fun s => crossing P (z s) B + ∑ e ∈ B, (load P (z s) e - 1))
        fun i => (hz i).odd B hB)
    rw [Law.avg_add, Law.avg_sum] at h
    simpa only [Law.avg_sub, Law.avg_const, hc, hload] using h

/-- Section 9, exact description inside the box. -/
theorem box_iff {P : L → Finset E} (hI : OddIntegral P) (x : L → ℝ) :
    (OddFeasible P x ∧ ∀ l, x l ≤ 1) ↔
    ∃ D : Law (Finset L), (∀ i e, Hits P (D.out i) e) ∧
        ∀ l, D.prob (fun S => l ∈ S) = x l := by
  constructor
  · rintro ⟨hx, hbox⟩
    obtain ⟨D, hc, hp⟩ := box_decomposition hI hx
    exact ⟨D, hc, fun l => (hp l).trans (min_eq_right (hbox l))⟩
  · rintro ⟨D,hc,hp⟩
    constructor
    · have h : OddFeasible P (fun l => D.prob (fun S => l ∈ S)) :=
        mixture_feasible D (fun S l => bit (l ∈ S)) (fun i => cover_feasible (hc i))
      exact funext hp ▸ h
    · intro l
      rw [← hp l]
      exact D.prob_le_one _

#print axioms box_iff
end WTAP.Local
