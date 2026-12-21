module

public import Sharp.Packed

@[expose] public section

/-! Integer tests for a supporting line and a source anchor. -/
namespace WTAP.Taper

open BinaryEnvelope.Packed

def knot (y i : Nat) : Nat := lane y i

/-- At the knot j the adjacent rates bracket v, in units of 1/C. -/
def validJ (N y v j : Nat) : Bool :=
  let u := knot y j
  Nat.ble j N &&
  (Nat.beq j 0 || Nat.ble v (Nat.mul N (Nat.sub (knot y (Nat.sub j 1)) u))) &&
  (Nat.beq j N || Nat.ble (Nat.mul N (Nat.sub u (knot y (Nat.add j 1)))) v)

/-- R represents a point R/(N*C). When s is below the last ordinate the
source test needs no anchor, so in that case R may be arbitrary. -/
def validR (N C y s R : Nat) : Bool :=
  let i := Nat.div R C
  let t := Nat.mod R C
  Nat.ble s (knot y N) || Nat.beq R (Nat.mul N C) ||
  (Nat.ble (Nat.add i 1) N &&
   Nat.ble (Nat.add (Nat.mul (knot y i) (Nat.sub C t))
                    (Nat.mul (knot y (Nat.add i 1)) t)) (Nat.mul s C))

/-- The nonnegative loss has denominator N*C*C. -/
def loss (N C y s v R j : Nat) : Nat :=
  let z := knot y j
  let D := Nat.mul N C
  bif Nat.ble s z then 0 else
    Nat.sub (Nat.add (Nat.mul s D) (Nat.mul R v))
            (Nat.add (Nat.mul z D) (Nat.mul (Nat.mul j C) v))

end WTAP.Taper
