module

public import Mathlib.Tactic.FieldSimp
public import Uniform.Frontier.RealIntegralCore

@[expose] public section


/-! # Reduction of the signed degree decomposition to rigid points

For a nonzero feasible direction that preserves all tight inequalities,
move to the first newly tight inequality. The number of positive slacks
decreases. A direction with just one sign needs only the cheaper endpoint.
Consequently the reduction does not need upper bounds on coordinates.
-/

open Finset
open scoped Classical
noncomputable section
namespace WTAP.Local.Signed

private theorem first_stop {I : Type} [Fintype I] (s d : I → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hd : ∀ i, s i = 0 → d i = 0) (hn : ∃ i, d i < 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ s i + t*d i) ∧
      (∃ i, 0 < s i ∧ s i + t*d i = 0) := by
  let L := univ.filter (fun i => d i < 0)
  have hl : L.Nonempty := by
    obtain ⟨i,hi⟩ := hn
    exact ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨k,hk,hmin⟩ := L.exists_min_image (fun i => s i / (-d i)) hl
  have hdk : d k < 0 := (mem_filter.mp hk).2
  have hsk : 0 < s k := (hs k).lt_of_ne (fun he => hdk.ne (hd k he.symm))
  let t := s k / (-d k)
  have ht : 0 < t := div_pos hsk (neg_pos.mpr hdk)
  refine ⟨t,ht,?_,k,hsk,?_⟩
  · intro i
    rcases lt_or_ge (d i) 0 with hi|hi
    · have hti : t ≤ s i / (-d i) := hmin i (mem_filter.mpr ⟨mem_univ _,hi⟩)
      have := (le_div_iff₀ (neg_pos.mpr hi)).mp hti
      linarith
    · exact add_nonneg (hs i) (mul_nonneg ht.le hi)
  · have hh : t * (-d k) = s k := div_mul_cancel₀ _ (neg_pos.mpr hdk).ne'
    linarith

variable {V K : Type} [Fintype K] [Fintype V] [DecidableEq V]
  {H : Finset V} {A : K → V → ℤ} {b : V → ℤ} {x : K → ℝ}

/-- The redundancy check includes nonnegativity constraints and all valid odd
cuts. Non-cuts are assigned constant zero slack. -/
private def margins (H : Finset V) (A : K → V → ℤ) (b : V → ℤ) (x : K → ℝ) :
    K ⊕ Finset V → ℝ :=
  Sum.elim x (fun S => if S ⊆ H ∧ Odd (∑ v ∈ S, b v) then boundary A x S - 1 else 0)

private def changeRate (H : Finset V) (A : K → V → ℤ) (b : V → ℤ) (d : K → ℝ) :
    K ⊕ Finset V → ℝ :=
  Sum.elim d (fun S => if S ⊆ H ∧ Odd (∑ v ∈ S, b v) then boundary A d S else 0)

private def freeRows (H : Finset V) (A : K → V → ℤ) (b : V → ℤ) (x : K → ℝ) :=
  univ.filter (fun i => 0 < margins H A b x i)

omit [Fintype V] in
private theorem freeness (hx : Feasible H A b x) : ∀ i, 0 ≤ margins H A b x i := by
  rintro (l|S)
  · exact hx.nonneg _
  · simp only [margins, Sum.elim_inr]
    split
    next h => exact sub_nonneg.mpr (hx.odd S h.1 h.2)
    next => exact le_rfl

omit [Fintype V] in
private theorem vanishing (d : K → ℝ) (hz : ∀ l, x l = 0 → d l = 0)
    (ht : ∀ S, Tight H A b x S → boundary A d S = 0) :
    ∀ i, margins H A b x i = 0 → changeRate H A b d i = 0 := by
  rintro (l|S)
  · exact hz _
  · simp only [margins,changeRate, Sum.elim_inr]
    split
    next h => exact fun hh => ht S ⟨h.1,h.2,sub_eq_zero.mp hh⟩
    next => exact fun _ => rfl

omit [Fintype V] in
private theorem move_slack (d : K → ℝ) (t : ℝ) (i : K ⊕ Finset V) :
    margins H A b (fun l => x l + t*d l) i =
      margins H A b x i + t * changeRate H A b d i := by
  cases i with
  | inl l => rfl
  | inr S =>
    simp only [margins,changeRate, Sum.elim_inr]
    split
    · have hb : boundary A (fun l => x l + t*d l) S =
          boundary A x S + t * boundary A d S := by
        unfold boundary
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro l _
        split <;> simp
      rw [hb]
      ring
    · ring


private theorem movement (hx : Feasible H A b x) (d : K → ℝ)
    (hz : ∀ l, x l = 0 → d l = 0) (he : ∀ v ∈ H, eval A d v = 0)
    (ht : ∀ S, Tight H A b x S → boundary A d S = 0)
    (hn : ∃ l, d l < 0) :
    ∃ t : ℝ, 0 < t ∧ Feasible H A b (fun l => x l + t*d l) ∧
      (freeRows H A b (fun l => x l + t*d l)).card < (freeRows H A b x).card := by
  obtain ⟨l,hl⟩ := hn
  have vanish := vanishing d hz ht
  obtain ⟨t, hpos, hs, i, hi, hh⟩ := first_stop _ _ (freeness hx) vanish ⟨.inl l,hl⟩
  have good (j) : 0 ≤ margins H A b (fun l => x l + t*d l) j := by
    rw [move_slack]
    exact hs j
  refine ⟨t,hpos,⟨fun l => good (.inl l),?_,?_⟩,?_⟩
  · intro v hv
    have heq : eval A (fun l => x l + t*d l) v = eval A x v + t * eval A d v := by
      unfold eval
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring
    rw [heq, hx.eq v hv, he v hv, mul_zero, add_zero]
  · intro S hS ho
    have h := good (.inr S)
    simp only [margins, Sum.elim_inr, ite_eq_left (And.intro hS ho)] at h
    exact sub_nonneg.mp h
  · apply card_lt_card
    constructor
    · intro j hj
      have hp := (mem_filter.mp hj).2
      refine mem_filter.mpr ⟨mem_univ _, (freeness hx j).lt_of_ne ?_⟩
      intro hn
      rw [move_slack, vanish j hn.symm, mul_zero, add_zero] at hp
      exact hp.ne hn
    · intro h
      have hp := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,hi⟩))).2
      rw [move_slack] at hp
      exact hp.ne' hh

omit [Fintype V] [DecidableEq V] in
private theorem dominated_sol {y : K → ℝ} (hy : Solution H A b y) (hle : ∀ l, y l ≤ x l) :
    Solution H A b x := by
  obtain ⟨D,hd,hm⟩ := hy
  exact ⟨D,hd,fun l => (hm l).trans (hle l)⟩

omit [Fintype V] [DecidableEq V] in
private theorem mixture_sol {y z : K → ℝ} (hy : Solution H A b y) (hz : Solution H A b z)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : ∀ l, (1-p)*y l + p*z l = x l) :
    Solution H A b x := by
  obtain ⟨D,hd,hd'⟩ := hy
  obtain ⟨F,hf,hf'⟩ := hz
  refine ⟨D.mix F p hp hp', ?_, ?_⟩
  · rintro (i|i) v hv
    · exact hd i v hv
    · exact hf i v hv
  · intro l
    rw [Law.avg_mix]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hd' l) (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left (hf' l) hp)).trans_eq (hm l)


/-- Any feasible vector can be reduced to the rigid case, without changing
the incidence matrix or requiring boundedness or strict positivity. -/
theorem of_rigid (H : Finset V) (A : K → V → ℤ) (b : V → ℤ)
    (base : ∀ x : K → ℝ, Feasible H A b x → Rigid H A b x → Solution H A b x)
    (x : K → ℝ) (hx : Feasible H A b x) : Solution H A b x := by
  induction h : (freeRows H A b x).card using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hrig : Rigid H A b x
    · exact base _ hx hrig
    unfold Rigid at hrig
    push Not at hrig
    obtain ⟨d,hz,he,ht,i,hi⟩ := hrig
    have forward (hn : ∃ l, d l < 0) :
        ∃ t : ℝ, 0 < t ∧ Solution H A b (fun l => x l + t*d l) := by
      obtain ⟨t, hpos, hy, hlt⟩ := movement hx d hz he ht hn
      exact ⟨t,hpos,ih _ (hlt.trans_eq h) _ hy rfl⟩
    have backward (hn : ∃ l, 0 < d l) :
        ∃ u : ℝ, 0 < u ∧ Solution H A b (fun l => x l + u*(-d l)) := by
      have hz' : ∀ l, x l = 0 → -d l = 0 := fun l h => by rw [hz l h, neg_zero]
      have he' : ∀ v ∈ H, eval A (fun l => -d l) v = 0 := by
        intro v hv
        simpa [eval, mul_neg, sum_neg_distrib] using he v hv
      have ht' : ∀ S, Tight H A b x S → boundary A (fun l => -d l) S = 0 := by
        intro S hS
        have h1 : boundary A (fun l => -d l) S = -boundary A d S := by
          unfold boundary
          rw [← sum_neg_distrib]
          apply sum_congr rfl
          intro l _
          split <;> simp
        rw [h1, ht S hS, neg_zero]
      obtain ⟨j,hj⟩ := hn
      obtain ⟨u,hpos,hy,hlt⟩ := movement hx (fun l => -d l) hz' he' ht'
        ⟨j,neg_neg_of_pos hj⟩
      exact ⟨u,hpos,ih _ (hlt.trans_eq h) _ hy rfl⟩
    by_cases hn : ∃ l, d l < 0
    · obtain ⟨t,ht,hy⟩ := forward hn
      by_cases hp : ∃ l, 0 < d l
      · obtain ⟨u,hu,hz⟩ := backward hp
        have htu := add_pos ht hu
        refine mixture_sol hy hz (t/(t+u)) (div_nonneg ht.le htu.le)
          ((div_le_one htu).mpr (le_add_of_nonneg_right hu.le)) ?_
        intro l
        field_simp
        ring
      · push Not at hp
        exact dominated_sol hy fun l =>
          add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le (hp l))
    · push Not at hn
      obtain ⟨u,hu,hy⟩ := backward ⟨i,(hn i).lt_of_ne (Ne.symm hi)⟩
      exact dominated_sol hy fun l =>
        add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hu.le (neg_nonpos.mpr (hn l)))

end WTAP.Local.Signed
end

