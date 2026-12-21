module

public import Uniform.Frontier.BinarySlicesKernel

@[expose] public section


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

def accept (d : Slices) : Bool :=
  decide d.shape && (List.range d.y.size).all (fun i =>
    acceptRow (d.atRow i) (d.cut i) (d.cut (i+1)))

def parallelRow (d : Data) (L U : Nat) : Bool :=
  let f := block d (prepare d.y) L U
  d.header && decide (0 < d.μ) &&
    ((List.range d.B).map fun b => Task.spawn fun _ => f b).all (·.get)

def parallel (d : Slices) : Bool :=
  decide d.shape && (List.range d.y.size).all (fun i =>
    parallelRow (d.atRow i) (d.cut i) (d.cut (i+1)))

theorem parallel_eq (d : Slices) : parallel d = accept d := by
  simp only [parallel,parallelRow,accept,acceptRow,List.all_map]
  rfl

end WTAP.BinaryEnvelope.Sharp
