module

public import Uniform.Frontier.SharingInput
public import Uniform.Frontier.SeparatorCore

@[expose] public section

/-!
Prepare the local decomposition input at one visit. Original columns
are the fresh portions in physical order. They are followed by singleton
slack columns in edge order. Only the original coordinates are supplied
in the budget vector. Its denominator uses the portion table alone.
-/
namespace WTAP.Frontier.Offer
open WTAP.Time Trimming Turing.MultiTapeTM

abbrev Task := Context × ℕ
abbrev taskEnc := encProd contextEnc encUnary
abbrev Data := Separator.Input × ℕ × ℕ × ℕ × List ℤ
abbrev dataEnc := encProd Separator.inputEnc
  (encProd encNat (encProd encUnary (encProd encUnary (encList encIntBin))))

def signed (x : Task) (e f : ℕ) : ℤ :=
  (if decide (e = f) then 1 else 0) -
    (if !(decide (Selection.dest x.1 e = x.2)) &&
      decide (source x.1.1 f = Selection.dest x.1 e) then 1 else 0)

def differences (x : Task) :=
  (List.range (edges x.1.1)).map fun e => (List.range (edges x.1.1)).map (signed x e)

def incidence (x : Task) :=
  (Sharing.fresh x.1 x.2).map fun r => (List.range (edges x.1.1)).map (Events.fullBit r.1)

def singletons (n : ℕ) :=
  (List.range n).map fun e => (List.range n).map fun f => decide (f = e)

def sep (x : Task) : Separator.Input :=
  let n := edges x.1.1
  (n,incidence x ++ singletons n,differences x)

def grid (x : Task) := 100000 * x.1.2.1

def charge (x : Task) (r : Sharing.Item) (j : ℕ) : ℤ :=
  ((r.1.2.1 * (Profiles.pair x.1 r.1).getD j 0 : ℕ) : ℤ)

def costs (x : Task) (marks : List ℕ) :=
  ((Sharing.fresh x.1 x.2).zip marks).map fun z => charge x z.1 z.2

def query (x : Task) (c : Marks.Tagged) : Data :=
  (sep x,grid x,1 + (Sharing.fresh x.1 x.2).length + edges x.1.1,(grid x).size,costs x c.2.2)

def issued (z : Sharing.Job) :=
  (Sharing.tickets z).map fun c => (c,query (z.1,z.2.1) c)

end WTAP.Frontier.Offer
