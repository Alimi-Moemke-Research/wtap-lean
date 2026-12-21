module

public import Uniform.Frontier.ProjectTime
public import Uniform.Frontier.Rank

@[expose] public section


/-!
Repairing one portion. The priority of a positive atom is the number
of edges of the segment that it covers. Ties use the old row index.
The prefix allocation is calculated by comparing integer ranks. Equal
outcomes are collected and zero masses removed before the next repair.
-/
namespace WTAP.Frontier.Repair
open WTAP.Time Compress Turing.MultiTapeTM

/-- Index of the purchased label, mask of edges and purchase budget. -/
abbrev Event := ℕ × Tape × ℚ
abbrev eventEnc := encProd encUnary (encProd keyEnc encRat)

def hits (rs : List Tape) (seg k : Tape) :=
  ((List.range rs.length).filter fun i =>
    seg.getD i false && !Masks.miss (rs.getD i []) k).length

def priority (rs : List Tape) (seg : Tape) (ks : List Tape) :=
  Raw.ranks (ks.map (hits rs seg))

def before (r : List ℕ) (w : List ℚ) (i : ℕ) :=
  ((List.range w.length).map fun j =>
    if decide (r.getD j 0 < r.getD i 0) then w.getD j 0 else 0).sum

def portion (r : List ℕ) (w : List ℚ) (b : ℚ) (i : ℕ) :=
  min (w.getD i 0) (max 0 (b - before r w i))

def moves (rs : List Tape) (a : Event) (t : Table) :=
  (List.range t.2.length).map (portion (priority rs a.2.1 t.1) t.2 a.2.2)

def rest (w u : List ℚ) :=
  (List.range w.length).map fun j => w.getD j 0 - u.getD j 0

def insertBit (l : ℕ) (k : Tape) := k.set l true

def balance (l : ℕ) (t : Table) (u : List ℚ) (k : Tape) :=
  Codec.massAt (t.1,rest t.2 u) k + Codec.massAt (t.1.map (insertBit l),u) k

def buy (l : ℕ) (t : Table) (u : List ℚ) : Table :=
  let keys := (t.1 ++ t.1.map (insertBit l)).dedup
  let ks := keys.filter fun k => decide (0 < balance l t u k)
  (ks,ks.map (balance l t u))

def step (rs : List Tape) (a : Event) (t : Table) := buy a.1 t (moves rs a t)

/-- All rational values in a repair lie on the input grid. -/
def Grid (d : ℕ) (q : ℚ) := ∃ z : ℤ, (d : ℚ) * q = z

end WTAP.Frontier.Repair
