module

public import Uniform.Frontier.ActiveVectorTime
public meta import Uniform.Frontier.ActiveVectorTime
public meta import Uniform.Frontier.TCutAnswer

@[expose] public section

/-!
A separation query first checks the homogeneous box and covering rows.
Upon success one T-cut call tests all odd rows. The difference matrix
is supplied as part of the input. No odd subsets are enumerated.
-/
namespace WTAP.Frontier.Separator
open ParityCut Turing.MultiTapeTM

abbrev Query := Input × Vector
abbrev queryEnc := encProd Separator.inputEnc vectorEnc

def axis (m i : ℕ) (b : ℤ) := (List.range m).map fun j => if decide (i = j) then b else 0
def lower (m i : ℕ) : Vector := (0,axis m i 1)
def upper (m i : ℕ) : Vector := (1,axis m i (-1))
def mass (m : ℕ) : Vector := (1,(List.range m).map fun _ => 0)
def cover (P : List Mask) (e : ℕ) : Vector :=
  (-1,P.map fun p => if p.getD e false then 1 else 0)

def direct (d : Input) : List Vector :=
  let m := d.2.1.length
  mass m :: ((List.range m).map (lower m) ++ (List.range m).map (upper m) ++
    (List.range d.1).map (cover d.2.1))

def screen (q : Query) : Option Vector := (direct q.1).find? fun r => decide (Active.dot q.2 r < 0)

def oddBit (z : ℤ) := z.natAbs.testBit 0

def complete (a : List ℤ) : Mask :=
  let A := a.map oddBit
  (count A).testBit 0 :: A

def maskedSum (A : Mask) (a : List ℤ) :=
  ((List.range A.length).map fun j => if A.getD j false then a.getD j 0 else 0).sum

def column (U : List (List ℤ)) (e : ℕ) := U.map fun r => r.getD e 0

def edge (a : List ℤ) (w : ℤ) : Flow.Edge :=
  let A := complete a
  ((first A,second A),w.toNat)

def linkEdge (q : Query) (l : ℕ) :=
  edge (q.1.2.2.map (maskedSum (q.1.2.1.getD l []))) (q.2.2.getD l 0)

def slackEdge (q : Query) (e : ℕ) :=
  edge ((column q.1.2.2 e).map Int.neg) (Active.dot q.2 (cover q.1.2.1 e))

def graph (q : Query) : Flow.Net × Mask :=
  ((q.1.1 + 1,(List.range q.1.2.1.length).map (linkEdge q) ++
    (List.range q.1.1).map (slackEdge q)),complete (q.1.2.2.map List.sum))

def shore (n : ℕ) (W : Mask) : Mask :=
  (List.range n).map fun i => !(decide (W.getD (i+1) false = W.getD 0 false))

def recover (d : Input) (W : Mask) :=
  let S := shore d.1 W
  (List.range d.1).map fun i => oddBit (maskedSum S (column d.2.2 i))

def rounded (k : ℕ) : ℤ := (k : ℤ) + if k.testBit 0 then 1 else 0
def oddVector (d : Input) (B : Mask) : Vector :=
  (-((count B : ℤ) + 1),d.2.1.map fun p => rounded (count (inside d.1 p B)))

def finish (q : Query) : Option Vector :=
  if decide (q.1.1 = 0) then none else
    let a := answer (graph q)
    if decide ((a.1 : ℤ) < q.2.1) then some (oddVector q.1 (recover q.1 a.2)) else none

def run (q : Query) : Option Vector := (screen q).elim (finish q) some

-- Total mass, lower and upper bounds, and an uncovered edge.
#guard run ((0,[],[]),-1,[]) == some (1,[])
#guard run ((0,[[]],[]),1,[-1]) == some (0,[1])
#guard run ((0,[[]],[]),1,[2]) == some (1,[-1])
#guard run ((1,[],[[1]]),1,[]) == some (-1,[])
#guard run ((0,[],[]),0,[]) == none

-- Half of each edge in a triangle passes all ordinary cover rows but
-- violates the odd row of the complete three-element set.
def triangle : Input :=
  (3,[[true,true,false],[true,false,true],[false,true,true]],[[1,0,0],[0,1,0],[0,0,1]])
#guard run (triangle,2,[1,1,1]) == some (-4,[2,2,2])
#guard run (triangle,2,[2,2,0]) == none

end WTAP.Frontier.Separator
