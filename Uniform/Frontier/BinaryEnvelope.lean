module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
Scalar bounds for a binary fork of the WTAP rounding algorithm.

For a fixed old activation mass q, Y is the potential as a function
of cumulative births. The proof permits a separate continuous slice Y
for each q. The nonnegative number P is the bonus at q.
-/

noncomputable section
namespace WTAP.BinaryEnvelope

open Set

/-- A nondecreasing allocation of a shared budget to one branch. -/
structure Side (g : ℝ) where
  W : ℝ → ℝ
  mono : MonotoneOn W (Icc 0 1)
  zero : W 0 = 0
  cap : W 1 ≤ g

variable {g : ℝ}

theorem Side.nonneg (s : Side g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ s.W t :=
  s.zero.ge.trans (s.mono ⟨le_rfl, zero_le_one⟩ ht ht.1)

/-- The envelope bound for every comparison value t. -/
def Test (s : Side g) (a T Δ : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, Δ ≤ a * s.W t + max (T - t) 0

/-- Required drop at old birth mass r and batch size a. -/
def drop (Y : ℝ → ℝ) (μ P r a : ℝ) : ℝ :=
  Y r - Y (r+a) - min (μ*a) P

/-- One comparison value per state suffices. If the inequality at t
were to fail, shorten the batch from its left end until the new target
is exactly t. This also reduces the available bonus. -/
theorem diagonal (s : Side g) (Y : ℝ → ℝ) {μ P q : ℝ}
    (hμ : 0 ≤ μ) (hP : 0 ≤ P) (hq : 0 ≤ q)
    (hc : ContinuousOn Y (Icc q 1))
    (hY : ∀ r ∈ Icc q 1, Y r ≤ 1)
    (check : ∀ r a : ℝ, q ≤ r → 0 < a → r + a ≤ 1 →
      drop Y μ P r a ≤ a * s.W (max (Y r - μ*q) 0))
    {r a : ℝ} (hr : q ≤ r) (ha : 0 < a) (hend : r+a ≤ 1) :
    Test s a (Y r - μ*q) (drop Y μ P r a) := by
  intro t ht
  rcases le_or_gt (Y r - μ*q) t with hle | hgt
  · have hb : max (Y r - μ*q) 0 ≤ t := max_le hle ht.1
    have hu : max (Y r - μ*q) 0 ∈ Icc (0 : ℝ) 1 := by
      exact ⟨le_max_right _ _, max_le
        ((sub_le_self _ (mul_nonneg hμ hq)).trans
          (hY r ⟨hr, (le_add_of_nonneg_right ha.le).trans hend⟩)) zero_le_one⟩
    exact (check r a hr ha hend).trans
      ((mul_le_mul_of_nonneg_left (s.mono hu ht hb) ha.le).trans
        (le_add_of_nonneg_right (le_max_right _ _)))
  rw [max_eq_left (sub_nonneg.mpr hgt.le)]
  rcases le_or_gt (drop Y μ P r a) (Y r - μ*q - t) with hle | h
  · exact hle.trans (le_add_of_nonneg_left (mul_nonneg ha.le (s.nonneg ht)))
  have hb : μ*q + t ∈ Ioo (Y (r+a)) (Y r) := by
    have hn : 0 ≤ min (μ*a) P := le_min (mul_nonneg hμ ha.le) hP
    unfold drop at h
    exact ⟨by linarith only [h, hn], by linarith only [hgt]⟩
  have hc' : ContinuousOn Y (Icc r (r+a)) :=
    hc.mono (Icc_subset_Icc hr hend)
  obtain ⟨u, hu, he⟩ :=
    intermediate_value_Ioo' (le_add_of_nonneg_right ha.le) hc' hb
  have hu' : q ≤ u := hr.trans hu.1.le
  have huend : u + (r+a-u) = r+a := by ring
  have hstep := check u (r+a-u) hu' (sub_pos.mpr hu.2) (huend.le.trans hend)
  unfold drop at hstep ⊢
  rw [huend, he, add_sub_cancel_left, max_eq_left ht.1] at hstep
  have hsmall : r+a-u ≤ a := by linarith only [hu.1]
  have hbonus := min_le_min (mul_le_mul_of_nonneg_left hsmall hμ) (le_refl P)
  have hw := mul_le_mul_of_nonneg_right hsmall (s.nonneg ht)
  linarith only [hstep, hbonus, hw]

variable {s t : Side g} {A B D E δ ε : ℝ}

/-- The envelope at zero caps the gain by the current deficit. -/
theorem Test.zero (h : Test s A D δ) : δ ≤ max D 0 := by
  simpa only [s.zero, mul_zero, zero_add, sub_zero] using h 0 ⟨le_rfl, zero_le_one⟩

/-- The envelope at one caps the gain per unit of mass by g. -/
theorem Test.cap (h : Test s A D δ) (hA : 0 ≤ A) (hD : D ≤ 1) : δ ≤ A*g := by
  have hh := h 1 ⟨zero_le_one, le_rfl⟩
  rw [max_eq_right (sub_nonpos.mpr hD), add_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left s.cap hA)

/-- Transfer a test from retained to full mass and from potential
to actual deficit. No comparison between the two deficits is needed. -/
theorem Test.raw {a T Δ : ℝ} (h : Test s a T Δ) (ha : a ≤ A) (hA : 0 ≤ A) (D : ℝ) :
    Test s A D (max (Δ - max (T-D) 0) 0) := by
  intro u hu
  refine max_le ?_ (add_nonneg (mul_nonneg hA (s.nonneg hu)) (le_max_right _ _))
  have hm : max (T-u) 0 ≤ max (T-D) 0 + max (D-u) 0 := by
    refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
    exact (show T-u = T-D + (D-u) by ring).le.trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  linarith only [h u hu, hm, mul_le_mul_of_nonneg_right ha (s.nonneg hu)]

/-- Complementarity of the two branches only needs an inequality. -/
def Compatible (s t : Side g) : Prop :=
  ∀ u ∈ Icc (0 : ℝ) 1, s.W u + t.W (1-u) ≤ g

theorem Compatible.symm (h : Compatible s t) : Compatible t s := by
  intro u hu
  have hh := h (1-u) ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
  rwa [sub_sub_cancel, add_comm] at hh

/-- Allocate the entire overlap to the larger denominator. -/
private theorem pair_left (h : Test s A D δ) (k : Test t B E ε)
    (hbudget : Compatible s t) (hA : 0 < A) (hB : 0 < B)
    (hD : D ≤ 1) (hE : E ≤ 1) :
    δ / A + ε / B ≤ g + max (D+E-1) 0 / A := by
  let u := min (1-E) 1
  have hu : u ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (sub_nonneg.mpr hE) zero_le_one, min_le_right _ _⟩
  have hv : 1-u ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
  have h₁ : max (D-u) 0 ≤ max (D+E-1) 0 := by
    apply max_le _ (le_max_right _ _)
    change D - min (1-E) 1 ≤ _
    rcases le_total (1-E) 1 with hmin | hmin
    · rw [min_eq_left hmin]
      exact (show D - (1-E) = D+E-1 by ring).le.trans (le_max_left _ _)
    · rw [min_eq_right hmin]
      exact (sub_nonpos.mpr hD).trans (le_max_right _ _)
  have h₂ : max (E-(1-u)) 0 = 0 := by
    have hu' : u ≤ 1-E := min_le_left _ _
    exact max_eq_right (by linarith only [hu'])
  have hδ : δ / A ≤ s.W u + max (D+E-1) 0 / A := by
    apply (div_le_iff₀ hA).mpr
    rw [add_mul, div_mul_cancel₀ _ hA.ne', mul_comm (s.W _)]
    exact (h u hu).trans (add_le_add le_rfl h₁)
  have hε : ε / B ≤ t.W (1-u) := by
    apply (div_le_iff₀ hB).mpr
    have hk := k (1-u) hv
    rwa [h₂, add_zero, mul_comm B] at hk
  linarith only [hδ, hε, hbudget u hu]

/-- Opposite arms satisfy exactly the quota inequality required for
two chains, even if a comparison potential is negative. -/
theorem Test.pair (h : Test s A D δ) (k : Test t B E ε)
    (hbudget : Compatible s t) (hA : 0 < A) (hB : 0 < B)
    (hD : D ≤ 1) (hE : E ≤ 1) :
    δ / A + ε / B ≤ g + max (D+E-1) 0 / max A B := by
  rcases le_total B A with hle | hle
  · rw [max_eq_left hle]
    exact pair_left h k hbudget hA hB hD hE
  · rw [max_eq_right hle, add_comm (δ / A), add_comm D E]
    exact pair_left k h hbudget.symm hB hA hE hD

end WTAP.BinaryEnvelope
end

#print axioms WTAP.BinaryEnvelope.diagonal
#print axioms WTAP.BinaryEnvelope.Test.raw
#print axioms WTAP.BinaryEnvelope.Test.pair
