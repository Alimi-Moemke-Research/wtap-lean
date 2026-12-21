module

public import Std

@[expose] public section

/-! # Exact integer checker for the numerical witness
This file is the executable part, with no tactics or external calls.
All integer computations use arbitrary precision. The fast inner loop
uses an array of prefix sums for each possible partial gain bin.
For a source i the proposed bounds are computed from scratch. -/

namespace WTAP.Cert.IntCheck

structure Row where
  w : Array Int
  p : Array Int
  Q : Nat
  deriving Inhabited

@[inline] def readAt (a : Array Int) (j : Nat) : Int := a[j]?.getD 0

def step : Int := 1642074
def width : Int := 2048000000
def knot : Int := 840741888
def C : Int := 49152000000
def E : Int := 42037094400000
def margin : Int := 26940276562500000

def rate (w : Array Int) (j h : Nat) : Int :=
  let x := 3 * (h : Int) * readAt w j
  min (2*x) (min (51200000+x) 153600000)

def sumI (n : Nat) (f : Nat → Int) : Int :=
  ((List.range n).map f).sum

def curve (p : Array Int) (x : Int) : Int :=
  knot * readAt p 0 + sumI 32 fun j =>
    (readAt p (j+1) - readAt p j) * min knot (max 0 (x - (j:Int)*knot))

def linearPart (w : Array Int) (t : Int) (h : Nat) : Int :=
  sumI 24 fun j => min width (max 0 (t - (j:Int)*width)) * rate w j h

structure Slice where
  pre : Array Int
  slope : Array Int
  deriving Inhabited

def slice (w : Array Int) (j : Nat) : Slice :=
  ⟨Array.ofFn fun h : Fin 257 => width * sumI j (fun k => rate w k h.val),
   Array.ofFn fun h : Fin 257 => if j < 24 then rate w j h.val else 0⟩

structure Table where
  row : Row
  data : Array Slice

def table (r : Row) : Table := ⟨r, Array.ofFn (fun j : Fin 25 => slice r.w j.val)⟩

structure Candidate where
  bins : Slice
  len : Int
  extra : Int

def prepare (r : Table) (Y x : Int) : Candidate :=
  let t := min C (max 0 (Y-x))
  let j := (t/width).toNat
  let s := r.data[j]?.getD default
  ⟨s,t - (j:Int)*width,curve r.row.p x * 2457600000⟩

@[inline] def evaluate (c : Candidate) (h : Nat) (cap : Int) : Int :=
  let g := readAt c.bins.pre h + c.len * readAt c.bins.slope h
  g * 273679 + min cap c.extra

def points (Y : Int) (i Q : Nat) : List Int :=
  let b := min (step*i) (knot*Q)
  let a := (List.range 33).map fun j : Nat => knot * (j:Int)
  let d := (List.range 25).map fun j : Nat => Y - width * (j:Int)
  (0 :: b :: a ++ d).filter fun x => decide (0 ≤ x ∧ x ≤ b)

def tasks (rows : List Table) (Y : Int) (i : Nat) : List Candidate :=
  rows.flatMap fun r => (points Y i r.row.Q).map (prepare r Y)

def bound (cs : List Candidate) (h : Nat) : Int :=
  let cap := 105092736 * E * (h:Int)
  cs.foldl (fun low c => min low (evaluate c h cap)) (2*C*E)

def line (rows : List Table) (u : Array Int) (i : Nat) : Array Int :=
  let Y := readAt u i + step*i
  let cs := tasks rows Y i
  Array.ofFn fun h : Fin 257 => bound cs h.val

def pair (u b : Array Int) (i d : Nat) : Bool :=
  let h := (d+63)/64
  let s := (64*h - d : Nat)
  let lhs := (s:Int) * readAt b (h-1) + (64-(s:Int)) * readAt b h
  let rhs := 64 * ((readAt u i - readAt u (i+d) - d*step)*E + d*margin)
  decide (rhs ≤ lhs)

def source (rows : List Table) (u : Array Int) (i : Nat) : Bool :=
  let b := line rows u i
  (List.range (16384-i)).all fun d => pair u b i (d+1)

def slopeCheck (u : Array Int) (i : Nat) : Bool :=
  let d := readAt u i - readAt u (i+1)
  decide (0 ≤ d ∧ d ≤ 4200000)

def ends (u : Array Int) : Bool :=
  decide (readAt u 0 = C ∧ readAt u 16384 ≤ -2394243072) &&
    (List.range 16384).all (slopeCheck u)

/-- The input rows give the 49 oriented cases in Table 1.
The profile and bonus domain tests are separate from this check. -/
def check (input : List Row) (u : Array Int) : Bool :=
  let rows := input.map table
  ends u && (List.range 16384).all (source rows u)

end WTAP.Cert.IntCheck

