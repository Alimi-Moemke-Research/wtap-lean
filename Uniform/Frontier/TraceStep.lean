module

public import Uniform.Frontier.TraceProject

@[expose] public section

/-!
Semantic transition at one vertex. Sharing is followed by all repairs
at that vertex. Compression may discard outcomes, while preserving the
probabilities of every piece and every missed edge.
-/
noncomputable section
namespace WTAP.Frontier.Trace
open WTAP.Time Trimming Price

variable (I : Input)

abbrev State := Law (RealPiece I)
abbrev Weights := RealPiece I → Choice → ℚ
abbrev Gain := Fin I.e → ℕ → ℝ → ℝ → ℝ
abbrev path := Geometry.path (Events.pieceArms I)
abbrev allow := Exec.allowed (Events.pieceArms I).birth
abbrev cast (w : Weights I) := fun p c => (w p c : ℝ)
abbrev joint (g : ℝ) := Exec.sharedCost (Events.pieceArms I).birth Trim.size g
abbrev repairCost (w : Weights I) := (Events.plan I).cost (cast I w)
abbrev gain (Φ : Gain I) := fun e t => Φ e t ((realCounts I e).a t)
abbrev payment (w : Weights I) := fun e => pad (Price.load (Events.pieceArms I).M (cast I w) e)

def Shared (g : ℝ) (Φ : Gain I) (i : ℕ) (u v : State I) : Prop :=
  Uses v (allow I (i+1)) ∧
  (∀ p, v.marg p - u.marg p ≤ joint I g i p) ∧
  (∀ e, v.miss (path I) e ≤ u.miss (path I) e) ∧
  ∀ e, v.miss (path I) e ≤ u.miss (path I) e - gain I Φ e i (u.miss (path I) e)

def Repaired (w : Weights I) (i : ℕ) (u v : State I) : Prop :=
  Uses v (allow I (i+1)) ∧
  (∀ p, v.marg p ≤ u.marg p + repairCost I w i p) ∧
  (∀ e, v.miss (path I) e ≤ u.miss (path I) e) ∧
  ∀ e, v.miss (path I) e ≤ max (u.miss (path I) e - payment I w e i) 0

def Step (g : ℝ) (Φ : Gain I) (w : Weights I) (i : ℕ) (u v : State I) : Prop :=
  Uses v (allow I (i+1)) ∧
  Update (path I) (joint I g) (repairCost I w) (gain I Φ) (payment I w) i u v

def Preserved (u v : State I) : Prop :=
  v.support ⊆ u.support ∧ (∀ p, v.marg p = u.marg p) ∧
    ∀ e, v.miss (path I) e = u.miss (path I) e

theorem initial_usage : Uses (Law.empty (RealPiece I)) (allow I 0) := by
  intro s hs
  by_cases h : s = ∅
  · simp [h]
  · simp [Law.empty,h] at hs

variable {I} {g : ℝ} {Φ : Gain I} {w : Weights I} {i : ℕ} {u v z y : State I}

theorem Preserved.uses (h : Preserved I u v) (hu : Uses u (allow I i)) :
    Uses v (allow I i) := by
  intro s hs
  exact hu s (Finset.mem_filter.mp (h.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩))).2

theorem Shared.compress (h : Shared I g Φ i u v) (hc : Preserved I v z) :
    Shared I g Φ i u z := by
  refine ⟨hc.uses h.1,fun p => ?_,fun e => ?_,fun e => ?_⟩
  · rw [hc.2.1]; exact h.2.1 p
  · rw [hc.2.2]; exact h.2.2.1 e
  · rw [hc.2.2]; exact h.2.2.2 e

theorem Step.of_parts (hs : Shared I g Φ i u v) (hr : Repaired I w i v z) :
    Step I g Φ w i u z := by
  refine ⟨hr.1,fun p => ?_,fun e => (hr.2.2.1 e).trans (hs.2.2.1 e),fun e => ?_⟩
  · linarith only [hs.2.1 p,hr.2.1 p]
  · exact (hr.2.2.2 e).trans (max_le_max (sub_le_sub_right (hs.2.2.2 e) _) le_rfl)

theorem Step.compress (h : Step I g Φ w i u v) (hc : Preserved I v z) :
    Step I g Φ w i u z := by
  refine ⟨hc.uses h.1,fun p => ?_,fun e => ?_,fun e => ?_⟩
  · rw [hc.2.1]; exact h.2.1 p
  · rw [hc.2.2]; exact h.2.2.1 e
  · rw [hc.2.2]; exact h.2.2.2 e

theorem Step.of_visit (hs : Shared I g Φ i u v) (hr : Repaired I w i v z)
    (hc : Preserved I z y) : Step I g Φ w i u y :=
  (of_parts hs hr).compress hc

#print axioms Step.of_visit
end WTAP.Frontier.Trace
end
