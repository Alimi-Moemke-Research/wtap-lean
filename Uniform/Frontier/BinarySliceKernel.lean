module

public import Uniform.Frontier.BinaryKernel

@[expose] public section


/-!
Test the ordinary source grid on an activation slice. The numerator
comparison is inclusive at both ends, so consecutive slices overlap
at a bonus knot. An empty slice contributes no constraints.
-/
namespace WTAP.BinaryEnvelope

def onSlice (M L U : Nat) (check : Nat → Int → Int → Bool)
    (i : Nat) (x t : Int) : Bool :=
  if (L : Int)*t ≤ x*M ∧ x*M ≤ (U : Int)*t then check i x t else true

def between (lo hi : Nat) : List Nat := List.range' lo (hi+1-lo)

/-- For an envelope crossing x = a - k*C, the condition
L*t ≤ M*x ≤ H*t bounds k between two rational endpoints.
Round both endpoints down and retest membership. -/
def envelopeRange (M C W L H : Nat) (a t : Int) : List Nat :=
  let lo := ((M*a - H*t)/(M*C : Int)).toNat
  let hi := ((M*a - L*t)/(M*C : Int)).toNat
  between lo (min W hi)

def Data.enumerateSliceAt (d : Data) (L U b : Nat) (s : Bool)
    (check : Nat → Int → Int → Bool) (i : Nat) : Bool :=
  if L*d.N ≤ (i+1)*d.M then
    let H := min U (d.cap b s)
    let test := d.checkedAt b s (onSlice d.M L U check) i
    let a := (d.W : Int)*d.y[i+1]?.getD 0
    let t := (d.W : Int)*d.μ
    test (i+1 : Nat) d.N &&
      (between L (min H ((i+1)*d.M/d.N))).all (fun m => check i m d.M) &&
      (envelopeRange d.M d.C d.W L H a t).all (fun k => test (a-k*d.C) t)
  else true

def Data.enumerateSlice (d : Data) (L U b : Nat) (s : Bool)
    (check : Nat → Int → Int → Bool) : Bool :=
  if L ≤ min U (d.cap b s) then
    (List.range d.N).all (d.enumerateSliceAt L U b s check)
  else true

def Data.acceptSlice (d : Data) (L U : Nat) : Bool :=
  let tree := BinarySuffix.prepare d.y
  d.header && decide (0 < d.μ) &&
    (List.range d.B).all fun b =>
      d.enumerateSlice L U b false (d.query tree b false) &&
      d.enumerateSlice L U b true (d.query tree b true)

end WTAP.BinaryEnvelope
