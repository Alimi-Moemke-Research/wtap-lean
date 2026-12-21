module

public import Uniform.Frontier.SeparatorGraph

@[expose] public section

/-!
Direct correctness of the integer separation reduction. The homogeneous
total is the capacity threshold. All slack capacities are nonnegative
after the explicitly listed rows have passed, even at zero total.
-/
namespace WTAP.Frontier.Separator
open Finset WTAP.Local WTAP.Local.Separation Signed WTAP.Time.Decomp
open scoped Classical
variable {E L : Type} {n : ℕ} [LinearOrder E] [Fintype L]
  (P : L → Finset E) (x : Data L)

def slack (e : E) := (∑ l, if e ∈ P l then x (some l) else 0) - x none

structure Regular : Prop where
  lower : ∀ i, 0 ≤ x i
  upper : ∀ l, 0 ≤ x none - x (some l)
  cover : ∀ e, 0 ≤ slack P x e

def weights : L ⊕ E → ℕ :=
  Sum.elim (fun l => (x (some l)).toNat) (fun e => (slack P x e).toNat)

def oddRow (L : Type) (B : Finset E) (h : Odd B.card) : Row L E := .inr (.inr (.inr ⟨B,h⟩))

theorem cone_of_regular (hx : Regular P x)
    (h : ∀ B hb, 0 ≤ evalZ P x (oddRow L B hb)) : Cone P (real x) := by
  apply cone_int.mpr
  rintro (i|l|e|⟨B,hb⟩)
  · exact hx.lower i
  · exact hx.upper l
  · exact hx.cover e
  · exact h B hb

variable [Fintype E] (ed : Fin n ≃ E) (U : E → E → ℤ)

theorem capacity_eq (ha : Sparse univ (matrix P U)) (hx : Regular P x)
    (W : Finset (Option E)) (hw : Odd (decode U W).card) :
    evalZ P x (oddRow L (decode U W) hw) =
      ((network ed P U).intCapacity (weights P x) W : ℤ) - x none := by
  let B := decode U W
  have he : (∑ e ∈ B, slack P x e) =
      (∑ l, ((P l ∩ B).card : ℤ) * x (some l)) - B.card * x none := by
    unfold slack
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_comm]
    congr 1
    apply sum_congr rfl
    intro l _
    rw [sum_ite_mem,inter_comm,sum_const,nsmul_eq_mul]
  have hc : ((network ed P U).intCapacity (weights P x) W : ℤ) =
      (∑ l, if Odd (P l ∩ B).card then x (some l) else 0) +
      ∑ e ∈ B, slack P x e := by
    rw [Graph.intCapacity,Fintype.sum_sum_type,Nat.cast_add,Nat.cast_sum,Nat.cast_sum]
    simp only [link_crosses ed P U ha,slack_crosses ed P U ha,weights,Sum.elim_inl,
      Sum.elim_inr,Nat.cast_ite,Nat.cast_zero,Int.toNat_of_nonneg (hx.lower _),
      Int.toNat_of_nonneg (hx.cover _),sum_ite_mem,univ_inter,B]
  rw [hc,he,← add_sub_assoc,← sum_add_distrib,sub_sub]
  conv_rhs => rhs; rhs; rw [← one_mul (x none)]
  rw [← add_mul]
  unfold oddRow
  rw [evalZ]
  congr 1
  apply sum_congr rfl
  intro l _
  unfold coeff B
  split <;> simp [add_mul,add_comm]

theorem accept_minimum (ha : Sparse univ (matrix P U)) (hu : Function.Surjective (parityRows U))
    (hx : Regular P x) (W : Finset (Option E))
    (hw : (network ed P U).IntMinimum (weights P x) W)
    (h : x none ≤ ((network ed P U).intCapacity (weights P x) W : ℤ)) : Cone P (real x) := by
  refine cone_of_regular P x hx fun B hb => ?_
  obtain ⟨V,rfl⟩ := decode_onto U hu B
  rw [capacity_eq P x ed U ha hx V hb]
  exact sub_nonneg.mpr (h.trans (Int.ofNat_le.mpr (hw.2 V ((terminal ed P U V).mpr hb))))

#print axioms capacity_eq
#print axioms accept_minimum
end WTAP.Frontier.Separator
