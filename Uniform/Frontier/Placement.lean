module

public import Uniform.Frontier.Bonus
public import Uniform.Frontier.Rank
public import Uniform.Frontier.RealBranchCore

@[expose] public section

/-!
Assign the mass of one old law to the 24 marks of one fresh piece.
The two arms supply unary ranks. The denominator, grid numerators and
profile heights are binary. The number of bins and profiles is fixed.
-/
namespace WTAP.Frontier.Placement
open Turing.MultiTapeTM

abbrev Vec := List ℕ
abbrev Bin := Fin 24
abbrev Frame := ℕ × Vec × Vec × Vec
abbrev Data := ℕ × Vec × Vec × Vec × Vec
abbrev vecEnc := encList encNat
abbrev frameEnc := encProd encNat (encProd vecEnc (encProd Raw.scoresEnc Raw.scoresEnc))
abbrev dataEnc := encProd encNat (encProd vecEnc (encProd Raw.scoresEnc
  (encProd Raw.scoresEnc vecEnc)))

def prior (x k : Vec) (i : ℕ) :=
  ((List.range x.length).map fun j =>
    if decide (k.getD j 0 < k.getD i 0) then x.getD j 0 else 0).sum

def fill (x k : Vec) (b : ℕ) : Vec :=
  (List.range x.length).map fun i => min (x.getD i 0) (b - prior x k i)

def spare (x y z : Vec) : Vec :=
  (List.range x.length).map fun i => x.getD i 0 - (y.getD i 0 + z.getD i 0)

def residual (x u : Vec) : Vec :=
  (List.range x.length).map fun i => x.getD i 0 - u.getD i 0

def ahead (i : Bin) := i.val
def behind (i : Bin) := i.rev.val

def quota (p : Bin → ℕ) (s : Finset Bin) (i : Bin) :=
  (s.filter fun j => p j < p i).card

/-- The first field of a frame is the bin width in grid units. -/
def slice (s : Finset Bin) (i : Bin) (z : Frame) : Vec :=
  let x := z.2.1
  let k := z.2.2
  let y := fill x k.1 (quota ahead s i * z.1)
  let v := fill x k.2 (quota behind s i * z.1)
  fill (spare x y v) k.1 z.1

def next (s : Finset Bin) (i : Bin) (z : Frame) : Frame :=
  (z.1, residual z.2.1 (slice s i z), z.2.2)

def column : List Bin → Frame → ℕ → Vec
  | [], _, _ => []
  | i :: js, z, j =>
    let s := (i :: js).toFinset
    if j = i.val then slice s i z else column js (next s i z) j

def frame (z : Data) : Frame := (z.1 / 24,z.2.1,z.2.2.1,z.2.2.2.1)

def pack (js : List Bin) (z : Data) : List Vec :=
  (List.range z.2.1.length).map fun o =>
    (List.range 24).map fun j => (column js (frame z) j).getD o 0

def shorter (p : Vec) (i j : Bin) : Bool :=
  decide (Branch.entry p i.val ≤ Branch.entry p j.val)

def bins (p : Vec) := (List.finRange 24).mergeSort (shorter p)

def profiles : List Vec := Branch.profile .base :: (List.finRange 16).flatMap fun i =>
  [Branch.profile (.same i), Branch.profile (.light i), Branch.profile (.heavy i)]

/-- Select among the fixed profiles before running the corresponding list of cuts. -/
def dispatch : List Vec → Data → List Vec
  | [], _ => []
  | p :: ps, z => if z.2.2.2.2 = p then pack (bins p) z else dispatch ps z

def run := dispatch profiles

theorem dispatch_spec (z : Data) (ps : List Vec) (hm : z.2.2.2.2 ∈ ps) :
    dispatch ps z = pack (bins z.2.2.2.2) z := by
  induction ps with
  | nil => simp at hm
  | cons p ps ih =>
    rw [dispatch]
    split
    · next he => rw [he]
    · next he => exact ih ((List.mem_cons.mp hm).resolve_left he)

theorem profile_mem (t : Branch.Row) : Branch.profile t ∈ profiles := by
  cases t with
  | base => exact List.mem_cons_self
  | heavy i | light i | same i =>
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, by simp, by simp⟩)

#print axioms dispatch_spec
end WTAP.Frontier.Placement
