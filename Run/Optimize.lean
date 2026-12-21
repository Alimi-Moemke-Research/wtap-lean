module

public import Run.Controller
public import Run.Rows
public import Lean.Util.CollectAxioms

@[expose] public section

/-!
A uniform deterministic polynomial-time approximation for weighted
tree augmentation. The first theorem rounds a supplied feasible rational
vector. The second machine takes only a labelled tree, links and nonnegative
rational costs. It solves the ordinary Cut LP and outputs an augmentation
on the original links or reports infeasibility.
-/
namespace WTAP.Compact
open WTAP.Time WTAP.Frontier

theorem binary_rounder :
    ∃ round : Tape → Tape, TidyPolyTime round ∧
      ∀ (I : Input) (c : Fin I.l → ℚ), (∀ i, 0 ≤ c i) →
        ∃ S, round (I.raw ++ Selection.Rational.encode c) = mask (outLab I.l) S ∧
          Undirected.Augments I.T I.ends S ∧
          (∑ i ∈ S, (c i : ℝ)) ≤ 185998001/100000000 * ∑ i, (c i : ℝ) * (I.r i : ℝ) := by
  obtain ⟨_,ht,hr⟩ := RowCalc.exists_program
  obtain ⟨f,time,correct⟩ := Coupling.rounder ht hr
  exact ⟨f,tidy time,correct⟩

/-- Uniformity includes the numerical rows, all allocations and conditional
purchases, bit bounds for every visit, and the final supported mask. -/
theorem weighted_tree_augmentation :
    ∃ algorithm : Tape → Tape, TidyPolyTime algorithm ∧
      ∀ I : Optimize.Instance,
        (algorithm I.raw = [false] ↔ ¬ ∃ S, Undirected.Augments I.T I.ends S) ∧
        ((∃ S, algorithm I.raw = true :: mask (outLab I.l) S ∧
          Undirected.Augments I.T I.ends S ∧
          (∀ z, Cut I.path z →
            (∑ i ∈ S, (I.c i : ℝ)) ≤ 185998001/100000000 * ∑ i, (I.c i : ℝ) * z i) ∧
          (∀ T, Undirected.Augments I.T I.ends T →
            (∑ i ∈ S, (I.c i : ℝ)) ≤ 185998001/100000000 * ∑ i ∈ T, (I.c i : ℝ))) ∨
         (algorithm I.raw = [false] ∧ (¬ ∃ S, Undirected.Augments I.T I.ends S) ∧
           (¬ ∃ z, Cut I.path z))) := by
  obtain ⟨_,ht,hr⟩ := RowCalc.exists_program
  obtain ⟨f,time,correct⟩ := Coupling.rounder ht hr
  exact Optimize.of_weighted_rounder (by norm_num : (0:ℝ) ≤ 185998001/100000000) time correct

#print axioms binary_rounder
#print axioms weighted_tree_augmentation

open Lean in
run_cmd do
  for decl in [``binary_rounder, ``weighted_tree_augmentation] do
    for ax in ← collectAxioms decl do
      unless ["propext", "Classical.choice", "Quot.sound"].contains ax.toString do
        throwError "Unexpected axiom {ax} in {decl}"

end WTAP.Compact
