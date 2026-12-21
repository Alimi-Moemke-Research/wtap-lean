module

public import Uniform.Frontier.FeasibleSpec

@[expose] public section

/-!
A feasible support on which no further deletion is possible gives a
unique solution of the restricted equations. The perturbation argument
comes from WTAP.Rational. Uniqueness applies even to signed solutions,
as returned by an unconstrained linear equation solver.
-/
namespace WTAP.BinarySystem
open Finset
open scoped Classical

variable {I J : Type} [Fintype I]

private theorem direction (A : I → J → Prop) (x : I → ℝ) (h : ¬Rigid A x) :
    ∃ g : I → ℝ, (∀ i, i ∉ pos x → g i = 0) ∧ (∀ j, total A g j = 0) ∧ ∃ i, 0 < g i := by
  unfold Rigid at h
  push Not at h
  obtain ⟨g,hg,hz,i,hi⟩ := h
  rcases lt_or_gt_of_ne hi with hn | hp
  · refine ⟨fun i => (-1)*g i, fun s hs => by simp [hg s hs], ?_, i, by simpa using hn⟩
    intro j
    rw [total_scale, hz, mul_zero]
  · exact ⟨g, hg, hz, i, hp⟩

private theorem shrink (A : I → J → Prop) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h : ¬Rigid A x) :
    ∃ y : I → ℝ, (∀ i, 0 ≤ y i) ∧ total A y = total A x ∧ pos y ⊂ pos x := by
  obtain ⟨g,hg,hz,i,hi⟩ := direction A x h
  have hi' : i ∈ pos g := mem_filter.mpr ⟨mem_univ _,hi⟩
  obtain ⟨s,hs,hmin⟩ := (pos g).exists_min_image (fun t => x t / g t) ⟨i,hi'⟩
  have hs' : 0 < g s := (mem_filter.mp hs).2
  have hxs : s ∈ pos x := by
    by_contra hn
    exact hs'.ne' (hg s hn)
  let a := x s / g s
  have ha : 0 ≤ a := div_nonneg (hx _) hs'.le
  let y (i : I) := x i - a * g i
  have he : y s = 0 := by unfold y a; rw [div_mul_cancel₀ _ hs'.ne',sub_self]
  have hsub : pos y ⊆ pos x := by
    intro t ht
    by_contra hn
    have hy : 0 < y t := (mem_filter.mp ht).2
    exact hn (mem_filter.mpr ⟨mem_univ _,by simpa [y,hg t hn] using hy⟩)
  refine ⟨y, ?_, ?_, (ssubset_iff_of_subset hsub).mpr ⟨s,hxs,?_⟩⟩
  · intro t
    apply sub_nonneg.mpr
    rcases le_or_gt (g t) 0 with hn | hp
    · exact (mul_nonpos_of_nonneg_of_nonpos ha hn).trans (hx _)
    · exact (le_div_iff₀ hp).mp (hmin t (mem_filter.mpr ⟨mem_univ _,hp⟩))
  · funext j
    unfold y
    rw [total_sub, hz, mul_zero, sub_zero]
  · intro hmem
    have : 0 < y s := (mem_filter.mp hmem).2
    exact this.ne' he

end WTAP.BinarySystem

namespace WTAP.Time.Schedule.System
open Finset BinarySystem

variable {I J : Type} [Fintype I] [DecidableEq I]

theorem recovery (A : System I J) (S : Finset I) (hp : A.possible S)
    (hm : ∀ x, A.feasible x → pos x ⊆ S → ∀ i ∈ S, i ∈ pos x) :
    ∃ x, A.feasible x ∧ Rigid A.mat x ∧ (A.restrict S).feasible x ∧
      ∀ y : I → ℝ, (∀ j, ((A.restrict S).den : ℝ) * total (A.restrict S).mat y j =
        (A.restrict S).rhs j) → y = x := by
  obtain ⟨x,hx,hs⟩ := hp
  have hr : Rigid A.mat x := by
    by_contra h
    obtain ⟨y,hy,he,hsub⟩ := BinarySystem.shrink A.mat x hx.1 h
    have hf : A.feasible y := ⟨hy,fun j => by rw [he,hx.2]⟩
    exact hsub.2 (Subset.trans hs (hm y hf (Subset.trans hsub.1 hs)))
  have ht := (A.restrict_iff (S := S)).mpr ⟨hx,hs⟩
  refine ⟨x,hx,hr,ht,?_⟩
  intro y hy
  let g (i : I) := y i - 1 * x i
  have hg (j : J ⊕ I) : total (A.restrict S).mat g j = 0 := by
    unfold g
    rw [total_sub, one_mul, sub_eq_zero]
    exact mul_left_cancel₀ (Nat.cast_pos.mpr (A.restrict S).positive).ne'
      ((hy j).trans (ht.2 j).symm)
  have hoff (i : I) (hi : i ∉ pos x) : g i = 0 := by
    have hn : i ∉ S := fun h => hi (hm x hx hs i h)
    simpa [total,mat,restrict,hn] using hg (.inr i)
  funext i
  simpa [g,sub_eq_zero] using hr g hoff (fun j => hg (.inl j)) i

#print axioms recovery
end WTAP.Time.Schedule.System
