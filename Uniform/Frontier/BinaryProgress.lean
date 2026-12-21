module

public import Uniform.Frontier.BinaryEnvelope
public import Uniform.Frontier.RealExecute
public import Uniform.Frontier.RealJointCore

@[expose] public section


/-!
The shared drop is computed directly from the change in potential.
It decreases by at most the shortfall of the current miss probability
from the comparison target. The schedule then pays for the same
activation increments and bonuses as in the original suffix argument.
-/
noncomputable section
namespace WTAP.BinaryEnvelope
open Finset Geometry
open scoped Classical
variable {n : ℕ} {E L : Type} [Fintype L] [Fintype E]
    {D : Price.Tree (Fin n) E} {μ k g : ℝ} {Y : ℝ → ℝ}

def gain (Y : ℝ → ℝ) (μ : ℝ) (c : Counts n) (P : ℕ → ℝ → ℝ)
    (i : ℕ) (a d : ℝ) : ℝ :=
  max (drop Y μ (P i (c.q i)) (c.r i) a - max (Y (c.r i) - μ*c.q i - d) 0) 0

/-- The suffix estimate closes the execution, even when the last target
is negative or the requested shared drop vanishes. -/
theorem finish (h₀ : Y 0 = 1) (h₁ : Y 1 ≤ μ-k)
    (c : Counts n) (P : ℕ → ℝ → ℝ) (u B : ℕ → ℝ) (hu : u 0 ≤ 1)
    (h : Progress c u μ k P (gain Y μ c P) B) : u n ≤ 0 := by
  refine criterion c u μ k P _ B h hu ?_ ?_ Y h₀.ge h₁ ?_
  · intro i _ d e hde
    exact max_le_max (sub_le_sub_left (max_le_max (sub_le_sub_left hde _) le_rfl) _) le_rfl
  · intro i _ d e hde
    unfold gain
    dsimp only
    have hh : max (Y (c.r i) - μ*c.q i - d) 0 ≤ max (Y (c.r i) - μ*c.q i - e) 0 + (e-d) :=
      max_le (by linarith only [le_max_left (Y (c.r i) - μ*c.q i - e) 0])
        (add_nonneg (le_max_right _ _) (sub_nonneg.mpr hde))
    generalize drop Y μ (P i (c.q i)) (c.r i) (c.a i) = b
    have hb := le_max_left (b - max (Y (c.r i) - μ*c.q i - d) 0) 0
    have hz := le_max_right (b - max (Y (c.r i) - μ*c.q i - d) 0) 0
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    exact max_le (by linarith only [hh,hb]) (by linarith only [hz,hde])
  · intro i _
    simp only [gain, sub_self, max_self, sub_zero, drop]
    linarith only [le_max_left
      (Y (c.r i) - Y (c.r i+c.a i) - min (μ*c.a i) (P i (c.q i))) 0]

/-- The full, untrimmed fresh load dominates the birth increment. -/
theorem fresh_bound (A : Price.Arms D L) {x : L → ℝ} {key : L → ℕ}
    (h : Cut (path A) x) (hi : Function.Injective key) (v : Fin n) (e : E) :
    (counts A h hi e).a v.val ≤
      load (Joint.paths (path (arms A key x)) (arms A key x).birth v)
        (fun i => Trim.size i.val) e := by
  rw [birth_sum A h hi, load]
  apply sum_le_sum
  intro i _
  exact Joint.mass_le (kept := Trim.retained) (path := path (arms A key x))
    (birth := (arms A key x).birth) (x := Trim.size) (fun p => (Trim.size_pos p).le)
    (fun f p hf => Trim.retained_on_path p hf) e i

#print axioms finish
#print axioms fresh_bound
end WTAP.BinaryEnvelope
end
