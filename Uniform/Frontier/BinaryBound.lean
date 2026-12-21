module

public import Uniform.Frontier.BinaryCertificate
public import Uniform.Frontier.BinaryCheck
public import Uniform.Frontier.BinaryRounding

@[expose] public section


/-!
The binary rounding theorem conditional only on a Boolean check of
an integer table. This reduction uses the three standard axioms.
-/
namespace WTAP.BinaryEnvelope

noncomputable def Data.factor (d : Data) := (d.g : ℝ) / d.C + 2 * ((d.μ : ℝ) / d.C)

theorem Data.rounding (d : Data) (hd : d.accept = true) :
    BinaryExpansion.BinaryRounding d.factor :=
  (d.certificate (d.accept_header hd) (d.accept_grid hd)).binary

open Undirected

theorem Data.gap (d : Data) (hd : d.accept = true) {V E L : Type}
    [Fintype V] [Fintype E] [Fintype L] {T : E → Bool → V} (hT : IsTree T)
    (ends : L → Bool → V) {x : L → ℝ} (hx : Cut (path T ends) x)
    (c : L → ℝ) (hc : ∀ l, 0 ≤ c l) :
    ∃ S, Augments T ends S ∧ ∑ l ∈ S, c l ≤ d.factor * ∑ l, c l * x l :=
  BinaryExpansion.gap (d.rounding hd) hT ends hx c hc

#print axioms Data.rounding
#print axioms Data.gap
end WTAP.BinaryEnvelope
