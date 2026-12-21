module

public import Uniform.Frontier.RealIntegralCore
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

@[expose] public section


/-!
# Coupling the two sides of a tight odd boundary

An integral solution of the inner signed equations has positive multiplicity on
the boundary by parity. Unit total fractional weight forces equality on each
boundary label, and exactly one crossing in every atom of positive probability.
We couple the two laws by matching this label. Zero-probability atoms are removed
so the conclusions are pointwise on the output index type.
-/

noncomputable section

namespace WTAP.Local.Signed

open Finset
open scoped Classical

variable {V K : Type}

theorem crossing_positive [Fintype K] {A : K → V → ℤ} {b : V → ℤ} {S : Finset V}
    (ho : Odd (∑ v ∈ S, b v)) (z : K → ℕ)
    (hz : ∀ v ∈ S, eval A (fun l => z l) v = (b v : ℝ)) :
    1 ≤ ∑ l ∈ crossingLabels A S, z l := by
  have he (v : V) (hv : v ∈ S) : b v = ∑ l, A l v * (z l : ℤ) := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    exact (hz v hv).symm
  by_contra hl
  have hzero : ∑ l ∈ crossingLabels A S, z l = 0 := by omega
  apply Int.not_even_iff_odd.mpr ho
  rw [sum_congr rfl he, sum_comm]
  apply even_sum
  intro l _
  rw [← sum_mul]
  by_cases h : Odd (∑ v ∈ S, A l v)
  · have hh : z l = 0 := sum_eq_zero_iff.mp hzero l (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [hh]
  · exact (Int.not_odd_iff_even.mp h).mul_right _

namespace Stitch

variable (D F : Law (K → ℕ)) (C : Finset K) (x : K → ℝ)

def part (i : D.ι) (l : K) : ℝ := D.mass i * (D.out i l : ℝ)

theorem part_nonneg (i : D.ι) (l : K) : 0 ≤ part D i l :=
  mul_nonneg (D.nonneg i) (Nat.cast_nonneg _)

structure Saturated : Prop where
  row : ∀ i, ∑ l ∈ C, part D i l = D.mass i
  col : ∀ l ∈ C, ∑ i, part D i l = x l


theorem saturate (hC : ∑ l ∈ C, x l = 1) (hm : ∀ i, 1 ≤ ∑ l ∈ C, D.out i l)
    (hx : ∀ l, D.avg (fun z => (z l : ℝ)) ≤ x l) : Saturated D C x := by
  have hr (i : D.ι) (_ : i ∈ univ) : D.mass i ≤ ∑ l ∈ C, part D i l := by
    unfold part
    rw [← mul_sum]
    apply le_mul_of_one_le_right (D.nonneg _)
    exact_mod_cast hm i
  have hc (l : K) (_ : l ∈ C) : ∑ i, part D i l ≤ x l := hx l
  have h : ∑ i, ∑ l ∈ C, part D i l = 1 := by
    refine le_antisymm ?_ (D.total.symm.le.trans (sum_le_sum hr))
    rw [sum_comm]
    exact (sum_le_sum hc).trans_eq hC
  refine ⟨fun i => ((sum_eq_sum_iff_of_le hr).mp (D.total.trans h.symm) i (mem_univ i)).symm,
    (sum_eq_sum_iff_of_le hc).mp ?_⟩
  rw [sum_comm,h,hC]

theorem unit {D : Law (K → ℕ)} {C : Finset K} {x : K → ℝ}
    (h : Saturated D C x) (i : D.ι) (l : K) (hl : l ∈ C)
    (hp : part D i l ≠ 0) : ∀ k ∈ C, D.out i k = if k = l then 1 else 0 := by
  have hi := left_ne_zero_of_mul hp
  have hsum : (∑ k ∈ C, D.out i k) = 1 := by
    have hh := h.row i
    unfold part at hh
    rw [← mul_sum] at hh
    have he := mul_left_cancel₀ hi (hh.trans (mul_one _).symm)
    exact_mod_cast he
  have hpos : 1 ≤ D.out i l := by
    exact Nat.one_le_iff_ne_zero.mpr (fun hz => hp (by simp [part,hz]))
  have hle (k : K) (_ : k ∈ C) : (if k = l then 1 else 0) ≤ D.out i k := by
    split
    · subst k; exact hpos
    · exact Nat.zero_le _
  exact fun k hk => ((sum_eq_sum_iff_of_le hle).mp (by simp [hsum,hl]) k hk).symm


/-- Conditional independence given a common label. All numerators vanish on
a label of zero marginal, where division gives zero. -/
def joint (p : D.ι × F.ι) : ℝ :=
  ∑ l ∈ C, part D p.1 l * part F p.2 l / x l

variable {D F C x}

theorem marginal (hD : Saturated D C x) (hF : Saturated F C x) (i : D.ι) :
    ∑ j, joint D F C x (i,j) = D.mass i := by
  unfold joint
  rw [sum_comm, ← hD.row i]
  refine sum_congr rfl fun l hl => ?_
  dsimp only
  rw [← sum_div, ← mul_sum,hF.col l hl]
  by_cases hx : x l = 0
  · have hh : part D i l ≤ x l := by
      rw [← hD.col l hl]
      exact single_le_sum (f := fun j => part D j l) (fun j _ => part_nonneg D j l) (mem_univ i)
    simp [le_antisymm (hh.trans_eq hx) (part_nonneg D i l)]
  · exact mul_div_cancel_right₀ _ hx

theorem marginal' (hD : Saturated D C x) (hF : Saturated F C x) (j : F.ι) :
    ∑ i, joint D F C x (i,j) = F.mass j := by
  rw [← marginal hF hD j]
  exact sum_congr rfl fun i _ => sum_congr rfl fun l _ =>
    congrArg (· / x l) (mul_comm (part D i l) (part F j l))


theorem supported (hD : Saturated D C x) (hF : Saturated F C x)
    (p : D.ι × F.ι) (h : joint D F C x p ≠ 0) :
    ∀ l ∈ C, D.out p.1 l = F.out p.2 l := by
  by_contra he
  apply h
  apply sum_eq_zero
  intro l hl
  by_cases hd : part D p.1 l = 0
  · simp [hd]
  by_cases hf : part F p.2 l = 0
  · simp [hf]
  exact (he (fun k hk =>
    (unit hD p.1 l hl hd k hk).trans (unit hF p.2 l hl hf k hk).symm)).elim

def paired (hD : Saturated D C x) (hF : Saturated F C x) : Law (D.ι × F.ι) where
  ι := D.ι × F.ι
  mass := joint D F C x
  out := id
  nonneg p := by
    refine sum_nonneg fun l hl => div_nonneg
      (mul_nonneg (part_nonneg _ _ _) (part_nonneg _ _ _)) ?_
    rw [← hD.col l hl]
    exact sum_nonneg fun i _ => part_nonneg _ _ _
  total := by
    rw [Fintype.sum_prod_type]
    exact (sum_congr rfl fun i _ => marginal hD hF i).trans D.total

variable {X : Type}

/-- Retaining the index in the output is convenient when gluing equations. -/
def trim (G : Law X) : Law X where
  ι := {i : G.ι // G.mass i ≠ 0}
  mass i := G.mass i.val
  out i := G.out i.val
  nonneg i := G.nonneg _
  total := by
    rw [← sum_subtype (univ.filter fun i => G.mass i ≠ 0) (by simp) G.mass]
    rw [sum_filter_of_ne (by simp),G.total]


theorem trim_avg (G : Law X) (f : X → ℝ) : (trim G).avg f = G.avg f := by
  change (∑ i : {i : G.ι // G.mass i ≠ 0}, G.mass i.val * f (G.out i.val)) = _
  rw [← sum_subtype (univ.filter fun i => G.mass i ≠ 0) (by simp)
    (fun i => G.mass i * f (G.out i))]
  exact sum_filter_of_ne (fun i _ h => left_ne_zero_of_mul h)

theorem left_avg (hD : Saturated D C x) (hF : Saturated F C x) (f : D.ι → ℝ) :
    (trim (paired hD hF)).avg (fun p => f p.1) = ∑ i, D.mass i * f i := by
  rw [trim_avg]
  change (∑ p : D.ι × F.ι, joint D F C x p * f p.1) = _
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => by dsimp only; rw [← sum_mul, marginal hD hF]

theorem right_avg (hD : Saturated D C x) (hF : Saturated F C x) (f : F.ι → ℝ) :
    (trim (paired hD hF)).avg (fun p => f p.2) = ∑ j, F.mass j * f j := by
  rw [trim_avg]
  change (∑ p : D.ι × F.ι, joint D F C x p * f p.2) = _
  rw [Fintype.sum_prod_type,sum_comm]
  exact sum_congr rfl fun j _ => by dsimp only; rw [← sum_mul, marginal' hD hF]

end Stitch


open Stitch in
theorem couple [Fintype K] {A : K → V → ℤ} {b : V → ℤ} {x : K → ℝ} {S : Finset V}
    (ho : Odd (∑ v ∈ S, b v)) (ht : boundary A x S = 1) (D F : Law (K → ℕ))
    (hD : ∀ i v, v ∈ S → eval A (fun l => D.out i l) v = (b v : ℝ))
    (hF : ∀ i, ∑ l ∈ crossingLabels A S, F.out i l = 1)
    (mD : ∀ l, D.avg (fun z => (z l : ℝ)) ≤ x l)
    (mF : ∀ l, F.avg (fun z => (z l : ℝ)) ≤ x l) :
    ∃ G : Law (D.ι × F.ι),
      (∀ i, ∀ l ∈ crossingLabels A S, D.out (G.out i).1 l = F.out (G.out i).2 l) ∧
      (∀ l, G.avg (fun p => (D.out p.1 l : ℝ)) ≤ x l) ∧
      ∀ l, G.avg (fun p => (F.out p.2 l : ℝ)) ≤ x l := by
  have ht' : ∑ l ∈ crossingLabels A S, x l = 1 := by
    rw [crossingLabels,sum_filter]; exact ht
  have h₁ := saturate D _ _ ht' (fun i => crossing_positive ho _ (hD i)) mD
  have h₂ := saturate F _ _ ht' (fun i => (hF i).ge) mF
  exact ⟨trim (paired h₁ h₂), fun i => supported h₁ h₂ i.val i.property,
    fun l => (left_avg h₁ h₂ (fun i => (D.out i l : ℝ))).le.trans (mD l),
    fun l => (right_avg h₁ h₂ (fun j => (F.out j l : ℝ))).le.trans (mF l)⟩

end WTAP.Local.Signed
end
