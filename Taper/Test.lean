module

public import Taper.Edge

@[expose] public section

/-! A hint supplies a position on the potential and a knot of a
supporting line. All hints are checked before use. -/
namespace WTAP.Taper

def anchor (a : Nat) := Nat.mod a 4503599627370496
def foot (a : Nat) := Nat.shiftRight a 52

def mark (d : Params) (y s v h : Nat) : Bool :=
  Nat.ble s d.C && validR d.N d.C y s (anchor h) && validJ d.N y v (foot h)

def fee (d : Params) (y s v h g : Nat) :=
  loss d.N d.C y s v (anchor h) (foot g)

def checkPair (d : Params) (y s z v u p q h g : Nat) : Bool :=
  let D := Nat.mul d.N d.C
  mark d y s v h && mark d y z u g &&
  Nat.ble (fee d y s v h h) (Nat.mul p D) &&
  Nat.ble (fee d y z u g g) (Nat.mul q D) &&
  Nat.ble (Nat.add (fee d y s u h g) (fee d y z v g h)) (Nat.mul (Nat.add p q) D)

def checkCell (d : Params) (y w : Nat) (e : Edge) (j a b h g : Nat) : Bool :=
  checkPair d y (high e a) (high e b) (pay d w j a) (pay d w j b)
    (low e a) (low e b) h g

end WTAP.Taper
