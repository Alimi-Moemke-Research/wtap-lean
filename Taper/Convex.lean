module

public import Uniform.Frontier.BinarySlices
public import Mathlib.Analysis.Convex.Function

@[expose] public section

/-!
For a convex polygonal potential on a uniform grid, two adjacent slopes
suffice to verify an affine support on the entire unit interval.
-/
noncomputable section
namespace WTAP.Taper
open WTAP.BinaryEnvelope WTAP.Grid

/-- Drop per unit length on grid cell i. -/
def rate (N C : ℕ) (a : Array ℤ) (i : ℕ) : ℝ :=
  N * (entry C a i - entry C a (i+1))

/-- The piecewise linear slopes are nondecreasing. -/
def Curved (N C : ℕ) (a : Array ℤ) : Prop :=
  ∀ i : ℕ, i+1 < N → rate N C a (i+1) ≤ rate N C a i

variable {N C : ℕ} {a : Array ℤ}

theorem Curved.anti (hc : Curved N C a) {i j : ℕ} (hij : i ≤ j) (hj : j < N) :
    rate N C a j ≤ rate N C a i := by
  induction hij with
  | refl => exact le_rfl
  | @step k _ ih => exact (hc k hj).trans (ih (by omega))

private theorem across {z : ℕ → ℝ} {i j : ℕ} (h : i ≤ j)
    (step : ∀ l, i ≤ l → l < j → z l ≤ z (l+1)) : z i ≤ z j := by
  induction h with
  | refl => exact le_rfl
  | @step k h ih =>
    exact (ih (fun l h₁ h₂ => step l h₁ (by omega))).trans (step k h (by omega))

private theorem shifted (hn : 0 < N) (C : ℕ) (a : Array ℤ) (i : ℕ) (v : ℝ) :
    (entry C a (i+1) + point N (i+1)*v) - (entry C a i + point N i*v) =
      (v - rate N C a i) / N := by
  have hn' : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [point_succ,rate]
  field_simp
  ring

/-- If the two adjacent slopes straddle -v, the line of slope -v through
the knot j is a lower bound everywhere. This includes the two end knots. -/
theorem support (hn : 0 < N) (hc : Curved N C a) {j : ℕ} {v : ℝ}
    (hj : j ≤ N) (hl : 0 < j → v ≤ rate N C a (j-1))
    (hr : j < N → rate N C a j ≤ v) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    entry C a j - (u - (j:ℝ)/N)*v ≤ interpolate N C a u := by
  let z (i : ℕ) := entry C a i + point N i * v
  have hz (i : ℕ) (hi : i ≤ N) : z j ≤ z i := by
    rcases le_total j i with h|h
    · refine across h ?_
      intro l hjl hli
      have h' := (hc.anti hjl (by omega)).trans (hr (by omega))
      apply sub_nonneg.mp
      rw [show z (l+1) - z l = _ from shifted hn C a l v]
      exact div_nonneg (sub_nonneg.mpr h') (Nat.cast_nonneg N)
    · apply neg_le_neg_iff.mp
      refine across (z := fun l => -z l) h ?_
      intro l _ hlj
      have h' := (hl (by omega)).trans (hc.anti (show l ≤ j-1 by omega) (by omega))
      apply neg_le_neg
      apply sub_nonpos.mp
      rw [show z (l+1) - z l = _ from shifted hn C a l v]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') (Nat.cast_nonneg N)
  have hi := cell_lt hn u
  have h₀ := mul_le_mul_of_nonneg_left (hz (cell N u) hi.le)
    (sub_nonneg.mpr (weight_le_one hn hu.2))
  have h₁ := mul_le_mul_of_nonneg_left (hz (cell N u + 1) hi) (weight_nonneg N hu.1)
  unfold z at h₀ h₁
  rw [point_succ] at h₁
  change entry C a j - (u - point N j)*v ≤ interpolant N (entry C a) u
  unfold interpolant
  linarith only [h₀,h₁,congrArg (fun x : ℝ => x*v) (coord hn u)]

/-- The extension of a whole cell is an affine lower bound. -/
theorem tangent (hn : 0 < N) (hc : Curved N C a) {i : ℕ} (hi : i < N)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    entry C a i - (u - (i:ℝ)/N)*rate N C a i ≤ interpolate N C a u :=
  support hn hc hi.le (fun _ => hc.anti (Nat.sub_le i 1) hi) (fun _ => le_rfl) hu

theorem on_cell (hn : 0 < N) (C : ℕ) (a : Array ℤ) (u : ℝ) :
    interpolate N C a u = entry C a (cell N u) -
    (u - (cell N u : ℝ)/N)*rate N C a (cell N u) := by
  have hn' : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  unfold interpolate interpolant weight rate
  field_simp
  ring

/-- Convexity follows by taking the supporting line of the cell containing
the given convex combination. -/
theorem convex (hn : 0 < N) (hc : Curved N C a) :
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) (interpolate N C a) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy b c hb hc' hs
  simp only [smul_eq_mul]
  let i := cell N (b*x + c*y)
  have hi : i < N := cell_lt hn _
  have hx' := mul_le_mul_of_nonneg_left (tangent hn hc hi hx) hb
  have hy' := mul_le_mul_of_nonneg_left (tangent hn hc hi hy) hc'
  rw [on_cell hn C a (b*x+c*y)]
  have he := congrArg (fun t : ℝ => t * (entry C a i + i/N * rate N C a i)) hs
  dsimp only [i] at hx' hy' he
  linarith only [hx',hy',he]

end WTAP.Taper
end

#print axioms WTAP.Taper.support
#print axioms WTAP.Taper.tangent
#print axioms WTAP.Taper.convex
