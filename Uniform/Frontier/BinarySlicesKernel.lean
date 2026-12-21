module

public import Uniform.Frontier.BinarySliceKernel

@[expose] public section


/-! # Exact acceptance for an array of activation intervals -/
namespace WTAP.BinaryEnvelope

structure Slices where
  base : Data
  cuts : Array Nat
  y : Array (Array Int)

namespace Slices

def cut (d : Slices) (i : Nat) := d.cuts[i]?.getD 0
def row (d : Slices) (i : Nat) := d.y[i]?.getD #[]
def atRow (d : Slices) (i : Nat) : Data := {d.base with y := d.row i}

/-- Only adjacent potentials are compared. -/
def shape (d : Slices) : Prop :=
  0 < d.y.size ∧ d.cuts.size = d.y.size+1 ∧ d.cut 0 = 0 ∧ d.cut d.y.size = d.base.M ∧
  ∀ i : Fin d.y.size, d.cut i.val < d.cut (i.val+1) ∧
    (i.val+1 < d.y.size → ∀ j : Fin (d.base.N+1),
      raw (d.row i.val) j.val ≤ raw (d.row (i.val+1)) j.val)

instance (d : Slices) : Decidable d.shape := by
  unfold shape
  infer_instance

def accept (d : Slices) : Bool :=
  decide d.shape && (List.range d.y.size).all (fun i =>
    (d.atRow i).acceptSlice (d.cut i) (d.cut (i+1)))

end Slices
end WTAP.BinaryEnvelope
