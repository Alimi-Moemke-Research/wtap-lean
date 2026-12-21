module

public import Taper.Test

@[expose] public section

namespace WTAP.Taper
open BinaryEnvelope.Packed

def hint (a i : Nat) := Nat.mod (Nat.shiftRight a (64*i)) 18446744073709551616

def scan (d : Params) (y w : Nat) (e : Edge) (a : Nat) : Bool :=
  let lo := hint a 0
  let n := hint a 1
  Nat.ble (e.l+1) e.h && Nat.ble e.h (tick d (d.W+1)) &&
  Nat.ble (tick d lo) e.l && Nat.ble e.h (tick d (lo+n)) &&
  allRows (fun i =>
    let j := lo+i
    checkCell d y w e j (max e.l (tick d j)) (min e.h (tick d (j+1)))
      (hint a (i+2)) (hint a (i+3))) n

end WTAP.Taper
