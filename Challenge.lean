module

public import Std
public import Cslib.Computability.Encoding.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise


/-!
# Binary rounding for the weighted tree augmentation Cut LP

The analytic theorem gives a factor of 47/25. The general theorem
takes a scalar certificate independent of the graph and yields a single
distribution with all marginal bounds. The barrier applies to that
certificate family. A second certificate gives the factor 185998001/100000000. Its fixed
integer data and all supporting-line tests are checked in Lean's kernel.
The general table theorems below cover a separate quadratic test.
The final two theorems cover the polynomial-time rounder and the full
approximation algorithm, including infeasibility detection.
-/
@[expose] public section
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

/-- Tree of secant thresholds used to minimize over each suffix of a potential. -/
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

end WTAP.BinarySuffix

namespace WTAP.BinaryEnvelope

/-- The two envelope rows and two bonus rows for a range of fork capacities. -/
structure Block where
  s : Array Int
  t : Array Int
  p : Array Int
  q : Array Int
  deriving Inhabited

/-- Grid resolutions and fixed-point numerators. The denominator is C. The field y
is overwritten by each potential row in turn before testing it. -/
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

/-- The list of integer knots in an inclusive interval. -/
def between (lo hi : Nat) : List Nat := List.range' lo (hi+1-lo)

end WTAP.BinaryEnvelope

/-! # Exact acceptance for an array of activation intervals -/
namespace WTAP.BinaryEnvelope

/-- An increasing partition of activation mass and the potential ordinates for each interval. -/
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

end Slices
end WTAP.BinaryEnvelope

/-!
Exact quadratic test. For a fixed source strip i write Nr=i+x.
The three possible traces are a constant bonus knot, q=r and a fixed
envelope knot. On each clipped cell all inputs are affine in x.
The gap is quadratic. We test its three Bernstein coefficients
simultaneously for all target knots j>i with the suffix minimizer.
-/
namespace WTAP.BinaryEnvelope.Sharp
open BinarySuffix

structure Line where
  a : Int
  b : Int

def Line.times (p : Line) (k : Int) : Line := ⟨p.a*k, p.b*k⟩
def Line.sub (p q : Line) : Line := ⟨p.a-q.a,p.b-q.b⟩
def Line.add (p : Line) (c : Int) : Line := ⟨p.a+c,p.b⟩
def num (p : Line) (u v : Int) := p.a*v + p.b*u

structure Window where
  l : Int
  d : Int
  r : Int
  e : Int

def unit : Window := ⟨0,1,1,1⟩
def Window.empty (w : Window) : Bool := decide (w.r*w.d < w.l*w.e)

/-- Impose a+b*x ≥ 0. Denominators of the two bounds stay positive. -/
def Window.cut (w : Window) (p : Line) : Window :=
  if p.b > 0 then
    if w.l*p.b < -p.a*w.d then ⟨-p.a,p.b,w.r,w.e⟩ else w
  else if p.b < 0 then
    if p.a*w.e < w.r*(-p.b) then ⟨w.l,w.d,p.a,-p.b⟩ else w
  else if p.a < 0 then ⟨1,1,0,1⟩ else w

def Window.band (w : Window) (p : Line) (lo hi : Int) : Window :=
  (w.cut (p.add (-lo))).cut ⟨hi-p.a,-p.b⟩

/-- Values of an integer interpolant, multiplied by the argument denominator. -/
def piece (v : Array Int) (p : Line) (D : Int) (k : Nat) : Line :=
  let a := raw v k
  ((p.add (-(k*D))).times (raw v (k+1)-a)).add (a*D)

/-- Polarization with the two rational arguments u/v and z/t. -/
def polar (Y : Array Int) (tree : Tree) (i : Nat) (K : Int) (A V : Line)
    (u v z t : Int) : Bool :=
  let f := num A u v*t + num A z t*v +
    (i*v+u)*num V z t + (i*t+z)*num V u v
  let s := num V u v*t + num V z t*v
  check Y tree (i+1) f (2*K*v*t) s

def bern (Y : Array Int) (tree : Tree) (i : Nat) (K : Int) (A V : Line) (w : Window) : Bool :=
  polar Y tree i K A V w.l w.d w.l w.d &&
  polar Y tree i K A V w.r w.e w.r w.e &&
  polar Y tree i K A V w.l w.d w.r w.e

def source (d : Data) (i : Nat) : Line := ⟨raw d.y i,raw d.y (i+1) - raw d.y i⟩

def test (d : Data) (tree : Tree) (i : Nat) (S : Int) (P V : Line) (w : Window) : Bool :=
  if w.empty then true else
    let K := (d.N : Int)*S
    let A := (source d i).times K
    bern d.y tree i K (A.sub (P.times d.N)) V w &&
    bern d.y tree i K A (V.add (d.μ*S)) w

def index (n : Nat) (D a : Int) : Nat := min (a/D).toNat (n-1)
def cells (n : Nat) (D : Int) (p : Line) : List Nat :=
  between (index n D (min p.a (p.a+p.b))) (index n D (max p.a (p.a+p.b)))

/-- Q/D is the activation mass. T/S is W times the envelope argument. -/
def trace (d : Data) (tree : Tree) (b : Nat) (s : Bool) (L H i : Nat)
    (Q : Line) (D : Int) : Bool :=
  let S := D*d.C
  let R : Line := ⟨i*D,D⟩
  let B := Q.times d.M
  let w := (unit.band B (L*D) (H*D)).cut (R.sub (Q.times d.N))
  if w.empty then true else
  let T := (((source d i).times D).sub (Q.times d.μ)).times d.W
  (cells d.M D B).all fun m =>
    let f := w.band B (m*D) ((m+1 : Nat)*D)
    let P := (piece (d.pay b s) B D m).times d.C
    (if min T.a (T.a+T.b) < 0 then
      test d tree i S P ⟨0,0⟩ (f.cut (T.times (-1))) else true) &&
    (cells d.W S T).all fun k =>
      test d tree i S P (piece (d.env b s) T S k) (f.band T (k*S) ((k+1 : Nat)*S))

def fixed (d : Data) (i k : Nat) : Line :=
  ((source d i).times d.W).add (-(k*d.C))

def row (d : Data) (tree : Tree) (b : Nat) (s : Bool) (L H i : Nat) : Bool :=
  if L*d.N ≤ (i+1)*d.M then
    let go := trace d tree b s L H i
    go ⟨i,1⟩ d.N &&
    (between L (min H ((i+1)*d.M/d.N))).all (fun m => go ⟨m,0⟩ d.M) &&
    (between (((d.M : Int)*d.W*raw d.y (i+1) - H*((d.W : Int)*d.μ))/(d.M*d.C : Int)).toNat
      (min d.W (((d.M : Int)*d.W*raw d.y i - L*((d.W : Int)*d.μ))/(d.M*d.C : Int)).toNat)).all
      (fun k => go (fixed d i k) ((d.W : Int)*d.μ))
  else true

/-- A whole source strip times an activation interval. We take the
bonus at the left endpoint and the envelope at its smallest argument.
Rounding the latter down keeps the suffix queries small. -/
def box (d : Data) (tree : Tree) (b : Nat) (s : Bool) (L H i : Nat) : Bool :=
  let v := d.slope b s i H d.M / ((d.M : Int) * d.C)
  test d tree i 1 ⟨raw (d.pay b s) L,0⟩ ⟨v,0⟩ unit

/-- Subdivide only on failure of the sufficient box test. At the
bottom level revert to the full trace test, without rounding. -/
def visit (d : Data) (tree : Tree) (b : Nat) (s : Bool) (i : Nat) : Nat → Nat → Nat → Bool
  | 0, L, H => row d tree b s L H i
  | z+1, L, H =>
    if L*d.N > (i+1)*d.M then true
    else box d tree b s L H i ||
      (if H ≤ L+3 then row d tree b s L H i else
        let mid := (L+H)/2
        visit d tree b s i z L mid && visit d tree b s i z mid H)

def branch (d : Data) (tree : Tree) (b : Nat) (s : Bool) (L U : Nat) : Bool :=
  let H := min U (d.cap b s)
  if L ≤ H then (List.range d.N).all (fun i => visit d tree b s i 7 L H) else true

def block (d : Data) (tree : Tree) (L U b : Nat) : Bool :=
  branch d tree b false L U && branch d tree b true L U

def acceptRow (d : Data) (L U : Nat) : Bool :=
  d.header && decide (0 < d.μ) &&
    (List.range d.B).all (block d (prepare d.y) L U)

/-- Check every activation interval and every fork using exact integer arithmetic. -/
def accept (d : Slices) : Bool :=
  decide d.shape && (List.range d.y.size).all (fun i =>
    acceptRow (d.atRow i) (d.cut i) (d.cut (i+1)))

end WTAP.BinaryEnvelope.Sharp

noncomputable section
namespace TreeAugmentation
open Finset
open scoped Classical

variable {V E L : Type}

/-- Both endpoints of an edge are on the same side of a cut. -/
def same (S : V → Prop) (e : Bool → V) : Prop := S (e false) ↔ S (e true)

/-- A cut has an empty side. -/
def trivialCut (S : V → Prop) : Prop := ∀ u v, S u ↔ S v

/-- Only e may cross this cut among tree edges. -/
def off (T : E → Bool → V) (e : E) (S : V → Prop) : Prop :=
  ∀ f, f ≠ e → same S (T f)

/-- A nonempty connected undirected graph in which every edge is a bridge. -/
def Tree (T : E → Bool → V) : Prop :=
  Nonempty V ∧ (∀ S, (∀ e, same S (T e)) → trivialCut S) ∧
  ∀ e, ∃ S, off T e S ∧ ¬trivialCut S

/-- Purchased links restore connectivity after any single tree edge or
purchased link fails. Distinct labels may have the same endpoints. -/
def Safe (T : E → Bool → V) (ends : L → Bool → V) (A : Finset L) : Prop :=
  (∀ e S, off T e S → (∀ l ∈ A, same S (ends l)) → trivialCut S) ∧
  ∀ i ∈ A, ∀ S, (∀ e, same S (T e)) → (∀ l ∈ A, l ≠ i → same S (ends l)) → trivialCut S

variable [Fintype E] [Fintype L]

/-- The nonnegative Cut LP, with a row for each fundamental tree cut. -/
def Feasible (T : E → Bool → V) (ends : L → Bool → V) (x : L → ℝ) : Prop :=
  (∀ l, 0 ≤ x l) ∧ ∀ e, 1 ≤ ∑ l, if ∃ S, off T e S ∧ ¬same S (ends l) then x l else 0

/-- All edge marginals are bounded in one distribution on safe sets. -/
def Rounds (T : E → Bool → V) (ends : L → Bool → V) (x : L → ℝ) (ρ : ℝ) : Prop :=
  ∃ p : Finset L → ℝ, (∀ A, 0 ≤ p A) ∧ (∑ A, p A) = 1 ∧
    (∀ A, 0 < p A → Safe T ends A) ∧ ∀ l, (∑ A, if l ∈ A then p A else 0) ≤ ρ * x l

/-- A monotone allocation of the shared budget on one side of a fork. -/
def Side (g : ℝ) (W : ℝ → ℝ) : Prop :=
  MonotoneOn W (Set.Icc 0 1) ∧ W 0 = 0 ∧ W 1 ≤ g

/-- The repair bonus is nonnegative and superadditive on the given domain. -/
def Bonus (P : ℝ → ℝ) (m : ℝ) : Prop :=
  P 0 = 0 ∧ (∀ s, 0 ≤ s → s ≤ m → 0 ≤ P s) ∧
    ∀ s t, 0 ≤ s → 0 ≤ t → s+t ≤ m → P s + P t ≤ P (s+t)

/-- One real inequality per activation mass q, cumulative birth mass r
and new batch a. Only the first coordinate of Y changes during this test. -/
def Step (Y : ℝ → ℝ → ℝ) (μ m : ℝ) (W P : ℝ → ℝ) : Prop :=
  ∀ q r a : ℝ, 0 ≤ q → q ≤ m → q ≤ r → 0 < a → r+a ≤ 1 →
    Y r q - Y (r+a) q - min (μ*a) (P q) ≤ a * W (max (Y r q - μ*q) 0)

/-- Scalar hypotheses, independent of all graphs and all cost vectors.
The allocation functions may be chosen separately for every mass pair. -/
def Conditions (g μ k : ℝ) (Y : ℝ → ℝ → ℝ) : Prop :=
  0 ≤ g ∧ 0 ≤ μ ∧ 0 ≤ k ∧
  (∀ q ∈ Set.Icc (0:ℝ) 1, ContinuousOn (fun r => Y r q) (Set.Icc q 1)) ∧
  (∀ q ∈ Set.Icc (0:ℝ) 1, ∀ r ∈ Set.Icc q 1, Y r q ≤ 1) ∧
  (∀ r ∈ Set.Icc (0:ℝ) 1, MonotoneOn (Y r) (Set.Icc 0 r)) ∧
  Y 0 0 = 1 ∧ Y 1 1 ≤ μ-k ∧
  ∀ m n : ℝ, 0 ≤ m → 0 ≤ n → m+n ≤ 1 →
    ∃ W Z P Q : ℝ → ℝ, Side g W ∧ Side g Z ∧ Bonus P m ∧ Bonus Q n ∧
      P m + Q n ≤ k ∧ (∀ t ∈ Set.Icc (0:ℝ) 1, W t + Z (1-t) ≤ g) ∧
      Step Y μ m W P ∧ Step Y μ n Z Q


variable [Fintype V] {T : E → Bool → V} (hT : Tree T) (ends : L → Bool → V)
    {x : L → ℝ} (hx : Feasible T ends x)
include hT hx

/-- Binary rounding gives one distribution that works for all nonnegative costs. -/
theorem binary_rounding {g μ k : ℝ} {Y : ℝ → ℝ → ℝ} (h : Conditions g μ k Y) :
    Rounds T ends x (g + 2*μ) := by
  sorry

/-- Unrestricted marginals on the original tree, with a fixed rational factor. -/
theorem compact_rounding : Rounds T ends x (185998001/100000000) := by
  sorry

/-- Unrestricted cost guarantee against any feasible Cut LP vector. -/
theorem compact_gap (c : L → ℝ) (hc : ∀ l, 0 ≤ c l) :
    ∃ A, Safe T ends A ∧ ∑ l ∈ A, c l ≤ (185998001/100000000) * ∑ l, c l * x l := by
  sorry

/-- A quartic potential gives a concrete bound using only the three standard axioms. -/
theorem analytic_rounding : Rounds T ends x (47/25) := by
  sorry

/-- The resulting bound on the integer optimum, including zero objectives. -/
theorem analytic_gap (c : L → ℝ) (hc : ∀ l, 0 ≤ c l) :
    ∃ A, Safe T ends A ∧ ∑ l ∈ A, c l ≤ (47/25) * ∑ l, c l * x l := by
  sorry

/-- Every integer table passing the quadratic tests yields simultaneous
marginal bounds. The table can be chosen independently of the tree. -/
theorem table_rounding (d : WTAP.BinaryEnvelope.Slices)
    (h : WTAP.BinaryEnvelope.Sharp.accept d = true) :
    Rounds T ends x ((d.base.g : ℝ) / d.base.C + 2 * ((d.base.μ : ℝ) / d.base.C)) := by
  sorry

/-- The same finite acceptance check suffices for the bound on every
nonnegative objective and every feasible real Cut LP solution. -/
theorem table_gap (d : WTAP.BinaryEnvelope.Slices)
    (h : WTAP.BinaryEnvelope.Sharp.accept d = true) (c : L → ℝ) (hc : ∀ l, 0 ≤ c l) :
    ∃ A, Safe T ends A ∧ ∑ l ∈ A, c l ≤
      ((d.base.g : ℝ) / d.base.C + 2 * ((d.base.μ : ℝ) / d.base.C)) * ∑ l, c l * x l := by
  sorry

omit hT hx in
/-- A limitation on the scalar hypotheses themselves. This places no
lower bound on the actual integrality gap of the Cut LP. -/
theorem strict_barrier {g μ k : ℝ} {Y : ℝ → ℝ → ℝ} (h : Conditions g μ k Y) :
    7/4 < g + 2*μ := by
  sorry

end TreeAugmentation
end

namespace TreeAugmentation

/-! ## Uniform bit complexity

Each of the next two statements fixes one machine before the instance is
quantified. Only a bit string is passed to the machine. The graph and
feasibility hypotheses specify on which encodings we require correctness.
-/
namespace BitModel

/-- On every bit string of length N, both time and work space are bounded
by c (N + 1)^d. The deterministic multitape machine cleans up its work
tapes within the same bounds. -/
def Polynomial (f : List Bool → List Bool) : Prop :=
  ∃ c d : ℕ, Turing.MultiTapeTM.ComputableTidilyInTimeAndSpaceOfLength
    f Cslib.Encoding.encBits Cslib.Encoding.encBits
    (fun N => c * (N + 1) ^ d) (fun N => c * (N + 1) ^ d)

def unary (n : ℕ) := List.replicate n true ++ [false]
def digits (n : ℕ) := n.log2 + 1
def word (k v : ℕ) := List.ofFn (fun j : Fin k => v.testBit j.val)
def field (v : ℕ) := unary (digits v) ++ word (digits v) v

/-- Encode a nonnegative rational by two length-prefixed binary fields. -/
def rational (q : ℚ) := field q.num.natAbs ++ field q.den

def pair {n : ℕ} (a : Bool → Fin n) :=
  word (digits n) (a false).val ++ word (digits n) (a true).val

def join {n : ℕ} (f : Fin n → List Bool) := (List.ofFn f).flatten

/-- Unary counts, then the tree edges, then each link with its rational
label. Endpoints take a fixed number of bits, least significant bit first. -/
def input {n e l : ℕ} (T : Fin e → Bool → Fin n) (links : Fin l → Bool → Fin n)
    (q : Fin l → ℚ) : List Bool :=
  unary n ++ unary e ++ unary l ++ join (fun j => pair (T j)) ++
    join (fun j => pair (links j) ++ field (q j).num.natAbs ++ field (q j).den)

def costs {l : ℕ} (c : Fin l → ℚ) := join fun j => rational (c j)

/-- One bit per original link in increasing index order. -/
def mask {l : ℕ} (S : Finset (Fin l)) := List.ofFn (fun j : Fin l => decide (j ∈ S))

end BitModel

/-- The rounder reads the tree and links labelled with a feasible rational
Cut LP vector, followed by the costs. It returns an augmentation on the
original links, with no restriction on the degrees of the input tree. -/
theorem binary_rounder :
    ∃ round : List Bool → List Bool, BitModel.Polynomial round ∧
      ∀ (n e l : ℕ) (T : Fin e → Bool → Fin n) (links : Fin l → Bool → Fin n)
        (x c : Fin l → ℚ), Tree T → Feasible T links (fun i => (x i : ℝ)) →
        (∀ i, 0 ≤ c i) →
        ∃ S, round (BitModel.input T links x ++ BitModel.costs c) = BitModel.mask S ∧
          Safe T links S ∧ (∑ i ∈ S, (c i : ℝ)) ≤
            185998001/100000000 * ∑ i, (c i : ℝ) * (x i : ℝ) := by
  sorry

/-- The full algorithm reads only the tree, links and nonnegative rational
costs. Failure is exact. On success the output mask meets the stated bound
against every feasible real Cut LP vector and every augmentation. -/
theorem weighted_tree_augmentation :
    ∃ algorithm : List Bool → List Bool, BitModel.Polynomial algorithm ∧
      ∀ (n e l : ℕ) (T : Fin e → Bool → Fin n) (links : Fin l → Bool → Fin n)
        (c : Fin l → ℚ), Tree T → (∀ i, 0 ≤ c i) →
        (algorithm (BitModel.input T links c) = [false] ↔ ¬ ∃ S, Safe T links S) ∧
        ((∃ S, algorithm (BitModel.input T links c) = true :: BitModel.mask S ∧
          Safe T links S ∧
          (∀ z, Feasible T links z →
            (∑ i ∈ S, (c i : ℝ)) ≤ 185998001/100000000 * ∑ i, (c i : ℝ) * z i) ∧
          (∀ A, Safe T links A →
            (∑ i ∈ S, (c i : ℝ)) ≤ 185998001/100000000 * ∑ i ∈ A, (c i : ℝ))) ∨
         (algorithm (BitModel.input T links c) = [false] ∧ (¬ ∃ S, Safe T links S) ∧
           (¬ ∃ z, Feasible T links z))) := by
  sorry

end TreeAugmentation
