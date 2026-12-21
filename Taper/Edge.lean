module

public import Taper.PriceDef
public import Taper.Header

@[expose] public section

namespace WTAP.Taper

/-- An affine path in (envelope argument, source threshold, bonus).
The shifted argument t+μ has scale C*M*W. Threshold and bonus have scale C. -/
structure Edge where
  l : Nat
  h : Nat
  s : Nat
  z : Nat
  p : Nat
  q : Nat

def shift (d : Params) : Nat := d.μ * d.M * d.W
def tick (d : Params) (j : Nat) : Nat := if j = 0 then 0 else shift d + (j-1)*d.C*d.M
def wage (w j : Nat) : Nat := knot w (j-1)
def blend (l h a b x : Nat) := (h-x)*a+(x-l)*b
def high (e : Edge) (x : Nat) := (blend e.l e.h e.s e.z x + (e.h-e.l-1))/(e.h-e.l)
def low (e : Edge) (x : Nat) := (blend e.l e.h e.p e.q x)/(e.h-e.l)
def pay (d : Params) (w j x : Nat) :=
  let a := tick d j
  let b := tick d (j+1)
  (blend a b (wage w j) (wage w (j+1)) x)/(b-a)

def pos (d : Params) (m s : Nat) := ((d.M-m)*d.μ + s*d.M)*d.W
def ordinate (d : Params) (y m : Nat) := knot y (m * (d.N/d.M))
def vert (d : Params) (y p m : Nat) : Edge :=
  let s := knot y d.N - 1
  let z := ordinate d y m
  ⟨pos d m s, pos d m z, s, z, knot p m, knot p m⟩
def slant (d : Params) (y p m : Nat) : Edge :=
  let s := ordinate d y (m+1)
  let z := ordinate d y m
  ⟨pos d (m+1) s, pos d m z, s, z, knot p (m+1), knot p m⟩
end WTAP.Taper
