module

public import Uniform.Frontier.BinaryKernel
public import Uniform.Frontier.BinaryFork

@[expose] public section


/-! # The common mesh for binary certificates -/
namespace WTAP.BinaryEnvelope
open WTAP.Grid
open scoped Classical

noncomputable section

def entry (C : ℕ) (v : Array ℤ) (i : ℕ) : ℝ := ((v[i]?.getD 0 : ℤ) : ℝ) / C

def interpolate (n C : ℕ) (v : Array ℤ) (x : ℝ) : ℝ :=
  WTAP.Grid.interpolant n (entry C v) x

variable {n : ℕ}

theorem interp_grid (hn : 0 < n) (C : ℕ) (v : Array ℤ) {i : ℕ} (hi : i ≤ n) :
    interpolate n C v ((i:ℝ)/n) = entry C v i :=
  interpolant_point hn _ i hi

theorem interp_cell (hn : 0 < n) (C : ℕ) (v : Array ℤ) {x u : ℝ} {i : ℕ}
    (hi : i < n) (hu : 0 ≤ u) (hu' : u ≤ 1) (ex : x*n = (i:ℝ) + u) :
    interpolate n C v x = (1-u)*entry C v i + u*entry C v (i+1) := by
  rcases hu'.eq_or_lt with he | hlt
  · subst u
    have hx : x = (↑(i+1 : ℕ) : ℝ) / n :=
      (eq_div_iff (Nat.cast_pos.mpr hn : (0:ℝ) < n).ne').mpr (by simpa using ex)
    rw [hx,interp_grid hn _ _ hi]
    simp
  · have hc : cell n x = i := by
      have hf : ⌊x * n⌋₊ = i := (Nat.floor_eq_iff (show 0 ≤ x*n by rw [ex]; exact add_nonneg (Nat.cast_nonneg _) hu)).mpr
        ⟨by linarith only [ex,hu], by linarith only [ex,hlt]⟩
      rw [cell,hf,min_eq_left (show i ≤ n-1 by omega)]
    have hw : weight n x = u := by rw [weight,hc,ex,add_sub_cancel_left]
    rw [interpolate, interpolant, hw, hc]

theorem interp_affine (hn : 0 < n) (C : ℕ) (v : Array ℤ) (i : ℕ) (hi : i < n) :
    ∃ a b : ℝ, ∀ x : ℝ, (i:ℝ) ≤ x*n → x*n ≤ (i:ℝ)+1 → interpolate n C v x = a*x+b := by
  refine ⟨n*(entry C v (i+1)-entry C v i), entry C v i - i*(entry C v (i+1)-entry C v i), ?_⟩
  intro x hl hh
  rw [interp_cell hn C v hi (sub_nonneg.mpr hl) (by linarith only [hh]) (by ring)]
  ring

def Data.grid (d : Data) (b : ℕ) (side : Bool) : Prop :=
  ∀ i j : ℕ, i < j → j ≤ d.N → ∀ q ∈ Set.Icc (0:ℝ) ((d.cap b side : ℝ) / d.M),
    q ≤ ((i+1:ℕ):ℝ)/d.N →
    entry d.C d.y i - entry d.C d.y j ≤
      ((j:ℝ)-(i:ℝ))/d.N * interpolate d.W d.C (d.env b side)
        (max (entry d.C d.y (i+1) - ((d.μ : ℝ)/d.C)*q) 0) +
      min (((d.μ : ℝ)/d.C) * (((j:ℝ)-(i:ℝ))/d.N)) (interpolate d.M d.C (d.pay b side) q)

end
end WTAP.BinaryEnvelope
