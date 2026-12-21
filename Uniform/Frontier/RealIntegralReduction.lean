module

public import Uniform.Frontier.RealIntegralCore
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section


/-! ## Reduction to signed degree equations

This is the incidence-matrix reduction behind the integrality theorem. It
spells out the signed equations, their odd cuts, and the change of variables
including the slack columns. -/

noncomputable section
namespace WTAP.Local.Signed

open Finset
open scoped Classical

private theorem parity_count {T : Type} (f : T → ℤ) (S : Finset T) :
    Odd (∑ t ∈ S, f t) ↔ Odd ((S.filter fun t => Odd (f t)).card) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha, filter_insert]
    by_cases h : Odd (f a)
    · rw [ite_eq_left h, card_insert_of_notMem (fun hm => ha (mem_filter.mp hm).1)]
      rw [Int.odd_iff, Nat.odd_iff] at ih ⊢
      rw [Int.odd_iff] at h
      omega
    · rw [ite_eq_right h]
      rw [Int.odd_iff, Nat.odd_iff] at ih ⊢
      rw [Int.odd_iff] at h
      omega

variable {E L : Type} [DecidableEq E] [Fintype E] [Fintype L]

theorem matrix_apply (P : L → Finset E) (U : E → E → ℤ) (z : L ⊕ E → ℝ) (v : E) :
    eval (matrix P U) z v =
      transform U (fun e => load P (fun l => z (.inl l)) e - z (.inr e)) v := by
  unfold eval transform
  rw [Fintype.sum_sum_type]
  simp only [matrix, Sum.elim_inl, Sum.elim_inr, Int.cast_neg, neg_mul,
    sum_neg_distrib, ← sub_eq_add_neg, mul_sub, sum_sub_distrib]
  congr 1
  unfold load
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset E))]
  apply sum_congr rfl
  intro l _
  simp only [Int.cast_sum, sum_mul, mul_ite, mul_zero, sum_ite_mem, univ_inter]

theorem boundary_withSlack (P : L → Finset E) (U : E → E → ℤ) (x : L → ℝ) (S : Finset E) :
    boundary (matrix P U) (withSlack P x) S = crossing P x (parityRows U S) +
       ∑ e ∈ parityRows U S, (load P x e - 1) := by
  unfold boundary crossing
  rw [Fintype.sum_sum_type]
  congr 1
  · apply sum_congr rfl
    intro l _
    have h : P l ∩ parityRows U S =
        (P l).filter (fun e => Odd (∑ v ∈ S, U v e)) := by ext; simp [parityRows]
    simp only [matrix, withSlack, Sum.elim_inl, h]
    simp only [sum_comm (s := S) (t := P l), parity_count (fun e => ∑ v ∈ S, U v e) (P l)]
  · unfold parityRows
    rw [sum_filter]
    apply sum_congr rfl
    intro e _
    have h : Odd (-(∑ v ∈ S, U v e)) ↔ Odd (∑ v ∈ S, U v e) :=
      ⟨fun h => by simpa using h.neg, fun h => h.neg⟩
    simp only [matrix, withSlack, Sum.elim_inr, sum_neg_distrib, h]

theorem feasible_signed {P : L → Finset E} {x : L → ℝ} (hx : OddFeasible P x)
    (U : E → E → ℤ) : Feasible univ (matrix P U) (rhs U) (withSlack P x) := by
  constructor
  · rintro (l|e)
    · exact hx.nonneg l
    · exact sub_nonneg.mpr (hx.cover e)
  · intro v _
    rw [matrix_apply]
    simp [withSlack,transform,rhs]
  · intro S _ hodd
    rw [boundary_withSlack]
    apply hx.odd
    unfold rhs at hodd
    rw [sum_comm] at hodd
    exact (parity_count (fun e => ∑ v ∈ S, U v e) univ).mp hodd


private theorem integral_random (r : ℝ) (hr : 0 ≤ r) :
    ∃ D : Law ℕ, D.avg (fun z => (z : ℝ)) = r := by
  let k := ⌊r⌋₊
  let a := r - k
  have ha : 0 ≤ a := sub_nonneg.mpr (Nat.floor_le hr)
  have ha' : a ≤ 1 := by
    have hk : r < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    unfold a
    linarith
  refine ⟨(Law.point k).mix (Law.point (k+1)) a ha ha', ?_⟩
  rw [Law.avg_mix]
  have h (x : ℕ) : (Law.point x).avg (fun z => (z : ℝ)) = x :=
    (Law.point x).avg_const x
  simp [h, a]
  ring

private theorem integral_increment {x : L → ℝ} (hx : ∀ l, 0 ≤ x l) :
    ∃ D : Law (L → ℕ), ∀ l, D.avg (fun z => (z l : ℝ)) = x l := by
  suffices h : ∀ C : Finset L, ∃ D : Law (L → ℕ),
      ∀ l ∈ C, D.avg (fun z => (z l : ℝ)) = x l by
    obtain ⟨D,hD⟩ := h univ
    exact ⟨D,fun l => hD l (mem_univ _)⟩
  intro C
  induction C using Finset.induction_on with
  | empty => exact ⟨Law.point (fun _ => 0), by simp⟩
  | @insert l C hl ih =>
    obtain ⟨D,hD⟩ := ih
    obtain ⟨F,hF⟩ := integral_random (x l) (hx l)
    refine ⟨(D.pair F).map (fun p k => if k = l then p.2 else p.1 k), ?_⟩
    intro k hk
    rw [Law.avg_map]
    by_cases h : k = l
    · subst k
      simpa [hF] using D.avg_pair F (fun _ => 1) (fun z => (z : ℝ))
    · have h' := (mem_insert.mp hk).resolve_left h
      simpa [h, hD k h'] using D.avg_pair F (fun z => (z k : ℝ)) (fun _ => 1)

omit [Fintype E] [DecidableEq E] in
theorem exact_means {P : L → Finset E} {x : L → ℝ}
    (D : Law (L → ℕ)) (hc : ∀ i e, Hits P (supp (D.out i)) e)
    (hx : ∀ l, D.avg (fun z => (z l : ℝ)) ≤ x l) :
    ∃ F : Law (L → ℕ), (∀ i e, Hits P (supp (F.out i)) e) ∧
        ∀ l, F.avg (fun z => (z l : ℝ)) = x l := by
  obtain ⟨G,hG⟩ := integral_increment (fun l => sub_nonneg.mpr (hx l))
  refine ⟨(D.pair G).map (fun p l => p.1 l + p.2 l), ?_, ?_⟩
  · intro i e
    obtain ⟨l,hl,he⟩ := hc i.1 e
    exact ⟨l, mem_supp.mpr (Nat.add_pos_left (mem_supp.mp hl) (G.out i.2 l)), he⟩
  · intro l
    rw [Law.avg_map]
    simp only [Nat.cast_add, Law.avg_add]
    have h₁ : (D.pair G).avg (fun p => (p.1 l : ℝ)) = D.avg (fun z => (z l : ℝ)) := by
      simpa using D.avg_pair G (fun z => (z l : ℝ)) (fun _ => 1)
    have h₂ : (D.pair G).avg (fun p => (p.2 l : ℝ)) = x l - D.avg (fun z => (z l : ℝ)) := by
      simpa [hG] using D.avg_pair G (fun _ => 1) (fun z => (z l : ℝ))
    rw [h₁,h₂]
    ring

/-- Integrality of the odd-cut LP from a signed degree decomposition and
    an injective change of rows with at most two nonzero entries per column. -/
theorem odd_of_degree (P : L → Finset E) (U : E → E → ℤ)
    (hU : Function.Injective (transform U)) (hA : Sparse univ (matrix P U))
    (hD : DegreeTheorem E (L ⊕ E)) : OddIntegral P := by
  intro x hx
  obtain ⟨D,he,hm⟩ := hD _ _ _ _ hA (feasible_signed hx U)
  refine exact_means (D.map (fun z l => z (.inl l))) ?_ (fun l => hm (.inl l))
  intro i e
  have hs : (fun t => load P (fun l => (D.out i (.inl l) : ℝ)) t - D.out i (.inr t))
      = (fun _ => (1 : ℝ)) := by
    apply hU
    funext v
    have h := he i v (mem_univ _)
    rw [matrix_apply] at h
    simpa [transform,rhs] using h
  by_contra hn
  have hl : load P (fun l => (D.out i (.inl l) : ℝ)) e = 0 := by
    apply sum_eq_zero
    intro l _
    split
    · rename_i h
      have hz : D.out i (.inl l) = 0 := Nat.eq_zero_of_not_pos
        (fun hh => hn ⟨l,mem_supp.mpr hh,h⟩)
      simp [hz]
    · rfl
  have h := congrFun hs e
  rw [hl] at h
  linarith [Nat.cast_nonneg (α := ℝ) (D.out i (.inr e))]

end WTAP.Local.Signed
end
