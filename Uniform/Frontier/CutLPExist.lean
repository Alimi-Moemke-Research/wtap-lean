module

public import Uniform.Frontier.CutLP

@[expose] public section


/-!
Existence of a joint primal and dual certificate for a cover instance.
A strict separator of the homogeneous system would itself produce
a capped fractional cover contradicting its separating inequality.
-/
namespace WTAP.Frontier.CutLP
open WTAP.Time Finset

variable {L E : Type} [Fintype L] [Fintype E] [DecidableEq L] [DecidableEq E]

/- Divide the separator's link weights by the proposed threshold and
cap at one. If the threshold is nonpositive, every link gets weight one. -/
omit [Fintype E] [DecidableEq L] in
private theorem cap_cover (P : L → Finset E) (h : ∀ e, ∃ l, e ∈ P l)
    (q : L → ℝ) (t : ℝ) (hq : ∀ l, 0 ≤ q l)
    (ha : ∀ e, t ≤ ∑ l, if e ∈ P l then q l else 0) :
    ∃ z : L → ℝ, (∀ l, 0 ≤ z l ∧ z l ≤ 1 ∧ t * z l ≤ q l) ∧
      ∀ e, 1 ≤ ∑ l, if e ∈ P l then z l else 0 := by
  let z (l : L) := if t ≤ q l then (1:ℝ) else q l / t
  have hz (l) : 0 ≤ z l ∧ z l ≤ 1 ∧ t * z l ≤ q l := by
    unfold z
    split
    next ht => exact ⟨zero_le_one,le_rfl,by rw [mul_one]; exact ht⟩
    next ht =>
      have ht' := lt_of_not_ge ht
      have hp := lt_of_le_of_lt (hq l) ht'
      exact ⟨div_nonneg (hq l) hp.le, (div_le_one hp).mpr ht'.le,
        (mul_div_cancel₀ _ hp.ne').le⟩
  refine ⟨z,hz,fun e => ?_⟩
  by_cases hn : ∃ l, e ∈ P l ∧ t ≤ q l
  · obtain ⟨l,hl,ht⟩ := hn
    have hu : (if e ∈ P l then z l else 0) = 1 := by simp [z,hl,ht]
    exact hu.ge.trans (single_le_sum (f := fun i => if e ∈ P i then z i else 0)
      (fun i _ => by split <;> first | exact (hz i).1 | exact le_rfl) (mem_univ l))
  · have hs (l) (hl : e ∈ P l) : ¬ t ≤ q l := fun ht => hn ⟨l,hl,ht⟩
    obtain ⟨l,hl⟩ := h e
    have hp := lt_of_le_of_lt (hq l) (lt_of_not_ge (hs l hl))
    refine le_trans ((one_le_div hp).mpr (ha e)) ?_
    rw [div_eq_mul_inv,sum_mul]
    refine le_of_eq (sum_congr rfl fun i _ => ?_)
    by_cases hi : e ∈ P i
    · simp [hi,z,hs i hi,div_eq_mul_inv]
    · simp [hi]

omit [DecidableEq L] in
private theorem separator_bound (P : L → Finset E) (C : L → ℕ)
    (h : ∀ e, ∃ l, e ∈ P l) (p : E → ℝ) (r q : L → ℝ) (t : ℝ)
    (hp : ∀ e, 0 ≤ p e) (hr : ∀ l, 0 ≤ r l) (hq : ∀ l, 0 ≤ q l)
    (hl : ∀ l, (∑ e, if e ∈ P l then p e else 0) ≤ r l + C l * t)
    (ha : ∀ e, t ≤ ∑ l, if e ∈ P l then q l else 0) :
    ∑ e, p e ≤ (∑ l, r l) + ∑ l, C l * q l := by
  obtain ⟨z,hz,hc⟩ := cap_cover P h q t hq ha
  calc
    ∑ e, p e ≤ ∑ e, p e * ∑ l, if e ∈ P l then z l else 0 :=
      sum_le_sum fun e _ => le_mul_of_one_le_right (hp e) (hc e)
    _ = ∑ l, (∑ e, if e ∈ P l then p e else 0) * z l := by
      simp only [mul_sum,sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
      rw [sum_comm]
    _ ≤ ∑ l, (r l + C l * t) * z l := sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_right (hl l) (hz l).1
    _ ≤ ∑ l, (r l + C l * q l) := by
      refine sum_le_sum fun l _ => ?_
      rw [add_mul,mul_assoc]
      exact add_le_add (mul_le_of_le_one_right (hr l) (hz l).2.1)
        (mul_le_mul_of_nonneg_left (hz l).2.2 (Nat.cast_nonneg _))
    _ = _ := sum_add_distrib

theorem exists_witness (P : L → Finset E) (C : L → ℕ) (h : ∀ e, ∃ l, e ∈ P l) :
    ∃ w, Alternative.Witness (coeff P C) w := by
  by_contra hn
  obtain ⟨v,hv⟩ := Alternative.strict (coeff P C) hn
  let p (e : E) := -v (.inl e)
  let r (l : L) := v (.inr (.inl l))
  let q (l : L) := v (.inr (.inr (.inl l)))
  let t := v (.inr (.inr (.inr ())))
  have hp (e) : 0 ≤ p e := by
    have hi := hv (.inr (.inr (.inl e)))
    simpa [p,Fintype.sum_sum_type,coeff,join,ite_mul] using hi.le
  have hr (l) : 0 ≤ r l := by
    have hi := hv (.inr (.inr (.inr (.inl l))))
    simpa [r,Fintype.sum_sum_type,coeff,join,ite_mul] using hi.le
  have hq (l) : 0 ≤ q l := by
    have hi := hv (.inr (.inr (.inr (.inr (.inr l)))))
    simpa [q,Fintype.sum_sum_type,coeff,join,ite_mul] using hi.le
  have hl (l) : (∑ e, if e ∈ P l then p e else 0) ≤ r l + C l * t := by
    have hi := hv (link l)
    simp [Fintype.sum_sum_type,coeff,join,link,ite_mul] at hi
    have he : (∑ e, if e ∈ P l then p e else 0) =
        -(∑ e, if e ∈ P l then v (.inl e) else 0) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun e _ => ?_
      split <;> simp [p]
    rw [he]
    simp [r,t]
    linarith only [hi]
  have ha (e) : t ≤ ∑ l, if e ∈ P l then q l else 0 := by
    have hi := hv (price e)
    simp [Fintype.sum_sum_type,coeff,join,price,ite_mul] at hi
    unfold q t
    linarith
  have hu := hv unit
  simp [Fintype.sum_sum_type,coeff,join,unit,neg_mul] at hu
  have hb := separator_bound P C h p r q t hp hr hq hl ha
  simp only [p,r,q,sum_neg_distrib] at hb
  linarith

#print axioms exists_witness
end WTAP.Frontier.CutLP
