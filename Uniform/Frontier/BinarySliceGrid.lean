module

public import Uniform.Frontier.BinaryMesh

@[expose] public section


/-! A common envelope and bonus table with a restricted activation interval. -/
namespace WTAP.BinaryEnvelope
noncomputable section

def Data.sliceGrid (d : Data) (L U b : ℕ) (side : Bool) : Prop :=
  ∀ i j : ℕ, i < j → j ≤ d.N → ∀ q ∈ Set.Icc ((L:ℝ)/d.M) ((↑(min U (d.cap b side)) : ℝ) / d.M),
    q ≤ ((i+1:ℕ):ℝ)/d.N →
    entry d.C d.y i - entry d.C d.y j ≤
      ((j:ℝ)-(i:ℝ))/d.N * interpolate d.W d.C (d.env b side)
        (max (entry d.C d.y (i+1) - ((d.μ : ℝ)/d.C)*q) 0) +
      min (((d.μ : ℝ)/d.C) * (((j:ℝ)-(i:ℝ))/d.N)) (interpolate d.M d.C (d.pay b side) q)

end
end WTAP.BinaryEnvelope
