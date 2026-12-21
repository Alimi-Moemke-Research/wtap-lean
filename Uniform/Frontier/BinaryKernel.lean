module

public import Std
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section


/-! The exact integer data, suffix search and header checks.
The Mathlib imports match the Challenge so that elaboration selects
the same instances in both exported terms. -/
namespace WTAP.BinarySuffix

/-- A rational threshold with denominator b+1, or negative infinity. -/
inductive Slope where
  | low
  | frac (a : Int) (b : Nat)
  deriving Inhabited

def passes (D V : Int) : Slope → Bool
  | .low => true
  | .frac a b => decide (a * D ≤ (b + 1 : Int) * V)

def smaller : Slope → Slope → Slope
  | .low, _ => .low
  | _, .low => .low
  | .frac a b, .frac c d =>
    if a * (d+1 : Int) ≤ c * (b+1 : Int) then .frac a b else .frac c d

def value (Y : Array Int) (D V : Int) (j : Nat) : Int :=
  D * Y.getD j 0 + (j : Int) * V

-- Cache the integral part of each threshold. A comparison of the
-- integral parts is conclusive unless they coincide.
def floorOf : Slope → Int
  | .low => 0
  | .frac a b => a / (b+1 : Int)

def gate (D V q b : Int) (s : Slope) : Bool :=
  match s with
  | .low => true
  | .frac _ _ => if b == q then passes D V s else decide (b < q)

inductive Tree where
  | leaf (j : Nat) (t : Slope) (b : Int)
  | fork (last : Nat) (t : Slope) (b : Int) (left right : Tree)
  deriving Inhabited

def Tree.lo : Tree → Slope
  | .leaf _ t _ => t
  | .fork _ t _ _ _ => t

def Tree.last : Tree → Nat
  | .leaf j _ _ => j
  | .fork j _ _ _ _ => j

/-- Slope at a given source, used directly for the zero bonus. -/
def Tree.atIndex (i : Nat) : Tree → Slope
  | .leaf _ t _ => t
  | .fork _ _ _ l r => if i ≤ l.last then l.atIndex i else r.atIndex i

/-- A position and its exact threshold. -/
abbrev Point := Nat × Slope

def secant (Y : Array Int) (j k : Nat) : Slope :=
  .frac (Y.getD j 0 - Y.getD k 0) (k-j-1)

/-- Can the earlier point take over from this stack entry? -/
def drop : Slope → Slope → Bool
  | .low, _ => true
  | _, .low => false
  | .frac a b, .frac c d => decide (a*(d+1 : Int) ≤ c*(b+1 : Int))

def tangent (Y : Array Int) (j : Nat) : List Point → Slope × List Point
  | [] => (.low, [])
  | p :: s =>
    let u := secant Y j p.1
    if drop u p.2 then tangent Y j s else (u,p::s)

/-- Insert positions from right to left, using the lower hull of the
already processed suffix to obtain each threshold. The stack is
returned alongside the tree to initialize the next recursive call. -/
def build (Y : Array Int) (a : Nat) : Nat → List Point → Tree × List Point
  | 0, s =>
    let u := tangent Y a s
    (.leaf a u.1 (floorOf u.1), (a,u.1)::u.2)
  | n+1, s =>
    let r := build Y (a+n/2+1) (n-n/2) s
    let l := build Y a (n/2) r.2
    let t := smaller l.1.lo r.1.lo
    (.fork (a+(n+1)) t (floorOf t) l.1 r.1, l.2)
termination_by n _ => n

/-- Prepare once per array. The spare leaf for the empty array
is never queried. -/
def prepare (Y : Array Int) : Tree := (build Y 0 (Y.size - 1) []).1

def search (i : Nat) (D V q : Int) : Tree → Option Nat
  | .leaf j t b => if i ≤ j ∧ gate D V q b t then some j else none
  | .fork last t b left right =>
    if i ≤ last ∧ gate D V q b t then
      search i D V q left <|> search i D V q right
    else none

/-- One query, with i inclusive and Y.size exclusive. -/
def check (Y : Array Int) (T : Tree) (i : Nat) (F D V : Int) : Bool :=
  if Y.size ≤ i then true
  else
    match search i D V (V/D) T with
    | none => false
    | some j => decide (F ≤ value Y D V j)

/-- Compare the difference to the bonus directly, avoiding separate
products of each tabulated value by D. -/
def strip (Y : Array Int) (T : Tree) (i : Nat) (P D V : Int) : Bool :=
  if Y.size ≤ i+1 then true
  else
    match search (i+1) D V (V/D) T with
    | none => false
    | some j => decide (D * (Y.getD i 0 - Y.getD j 0) ≤ ((j : Int) - i) * V + P)

end WTAP.BinarySuffix

namespace WTAP.BinaryEnvelope

structure Block where
  s : Array Int
  t : Array Int
  p : Array Int
  q : Array Int
  deriving Inhabited

structure Data where
  N : Nat
  W : Nat
  M : Nat
  B : Nat
  C : Nat
  g : Int
  μ : Int
  k : Int
  y : Array Int
  rows : Array Block

def Data.width (d : Data) := d.M / (2*d.B)
def Data.left (d : Data) (b : Nat) := d.M / 2 + b*d.width
def Data.cap (d : Data) (b : Nat) (j : Bool) :=
  if j then d.M - d.left b else d.left b + d.width
def Data.env (d : Data) (b : Nat) (j : Bool) :=
  let v := d.rows[b]?.getD default
  if j then v.t else v.s
def Data.pay (d : Data) (b : Nat) (j : Bool) :=
  let v := d.rows[b]?.getD default
  if j then v.q else v.p

def raw (v : Array Int) (i : Nat) := v[i]?.getD 0

def Data.sideChecks (d : Data) (b : Nat) (j : Bool) : Prop :=
  let w := d.env b j
  let p := d.pay b j
  let h := d.cap b j
  h ≤ d.M ∧ w.size = d.W+1 ∧ p.size = h+1 ∧
  raw w 0 = 0 ∧ raw w d.W ≤ d.g ∧
  (∀ i : Fin d.W, raw w i.val ≤ raw w (i.val+1)) ∧
  raw p 0 = 0 ∧ (∀ i : Fin (h+1), 0 ≤ raw p i.val) ∧
  ∀ i l : Fin (h+1), i.val+l.val ≤ h →
    raw p i.val + raw p l.val ≤ raw p (i.val+l.val)

instance (d : Data) (b : Nat) (j : Bool) : Decidable (d.sideChecks b j) := by
  unfold Data.sideChecks
  infer_instance

def Data.blockChecks (d : Data) (b : Nat) : Prop :=
  (∀ j : Bool, d.sideChecks b j) ∧
  (∀ i : Fin (d.W+1), raw (d.env b false) i.val + raw (d.env b true) (d.W-i.val) ≤ d.g) ∧
  ∀ i : Fin (d.M+1), d.left b ≤ i.val → i.val ≤ d.left b+d.width →
    raw (d.pay b false) i.val + raw (d.pay b true) (d.M-i.val) ≤ d.k

instance (d : Data) (b : Nat) : Decidable (d.blockChecks b) := by
  unfold Data.blockChecks
  infer_instance

def Data.checks (d : Data) : Prop :=
  0 < d.N ∧ 0 < d.W ∧ 0 < d.M ∧ 0 < d.C ∧ 0 < d.B ∧
  d.M = 2*(d.M/2) ∧ d.M/2 + d.B*d.width = d.M ∧
  0 ≤ d.g ∧ 0 ≤ d.μ ∧ 0 ≤ d.k ∧
  d.y.size = d.N+1 ∧ raw d.y 0 = d.C ∧ raw d.y d.N ≤ d.μ-d.k ∧
  (∀ i : Fin d.N, raw d.y (i.val+1) ≤ raw d.y i.val) ∧
  d.rows.size = d.B ∧ ∀ b : Fin d.B, d.blockChecks b.val

instance (d : Data) : Decidable d.checks := by
  unfold Data.checks
  infer_instance

def Data.header (d : Data) : Bool := decide d.checks

/-- Numerator on scale d C. At x = d the cell index is n and the
coefficient of the unused next entry is zero. -/
def evalNum (n : Nat) (v : Array Int) (x d : Int) : Int :=
  let a := (n : Int) * x
  let i := (a / d).toNat
  let r := a % d
  (d - r) * (v[i]?.getD 0) + r * (v[i+1]?.getD 0)

def Data.arg (d : Data) (i : Nat) (x t : Int) :=
  max (t * d.y[i+1]?.getD 0 - d.μ * x) 0

def Data.slope (d : Data) (b : Nat) (s : Bool) (i : Nat) (x t : Int) :=
  evalNum d.W (d.env b s) (d.arg i x t) (t*d.C)

def Data.constant (d : Data) (b : Nat) (s : Bool) (x t : Int) :=
  (d.N : Int) * d.C * evalNum d.M (d.pay b s) x t

def Data.scale (d : Data) (t : Int) := (d.N : Int) * (t * d.C)

def Data.intercept (d : Data) (i : Nat) (t v p : Int) :=
  d.scale t * d.y[i]?.getD 0 + (i:Int)*v - p

/-- Membership of x / b in the closed interval with upper endpoint
min (H / M) ((i + 1) / N), for positive denominators. -/
def inRange (M H N i : Nat) (x b : Int) : Bool :=
  decide (0 ≤ x ∧ x*M ≤ (H : Int)*b ∧ x*N ≤ ((i+1 : Nat) : Int)*b)

def Data.checkedAt (d : Data) (b : Nat) (s : Bool)
    (check : Nat → Int → Int → Bool) (i : Nat) (x t : Int) : Bool :=
  if inRange d.M (d.cap b s) d.N i x t then check i x t else true

def Data.enumerateAt (d : Data) (b : Nat) (s : Bool)
    (check : Nat → Int → Int → Bool) (i : Nat) : Bool :=
  let test := d.checkedAt b s check i
  test (i+1 : Nat) d.N &&
    (List.range (d.M+1)).all (fun m => test m d.M) &&
    (List.range (d.W+1)).all (fun k =>
      test ((d.W : Int)*(d.y[i+1]?.getD 0) - (k : Int)*d.C) ((d.W : Int)*d.μ))

def Data.enumerate (d : Data) (b : Nat) (s : Bool) (check : Nat → Int → Int → Bool) : Bool :=
  (List.range d.N).all (d.enumerateAt b s check)

open BinarySuffix

def Data.query (d : Data) (tree : Tree) (b : Nat) (s : Bool) (i : Nat) (x t : Int) : Bool :=
  let v := d.slope b s i x t
  let v' := v + d.μ * (t * d.C)
  strip d.y tree i (d.constant b s x t) (d.scale t) v &&
    passes (d.scale t) v' (tree.atIndex i)

def Data.accept (d : Data) : Bool :=
  let tree := prepare d.y
  d.header && decide (0 < d.μ) &&
    (List.range d.B).all fun b =>
      d.enumerate b false (d.query tree b false) &&
      d.enumerate b true (d.query tree b true)

end WTAP.BinaryEnvelope
