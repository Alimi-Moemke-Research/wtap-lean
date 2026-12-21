module

public import Run.LocalSpec
public import Run.JointSpec
public import Uniform.Frontier.PurchaseView
public import Uniform.Frontier.PurchaseBound

@[expose] public section

/-!
Run one binary local decomposition per parent. For joint purchase
masses q, k clears d*q across the entire table. At a parent with
numerator a the local denominator is a*k. The factor a cancels when
the conditional law is multiplied by the parent's probability.
-/
namespace WTAP.Frontier.ExactBatch
open WTAP.Time Trimming Turing.MultiTapeTM

abbrev Args := Sharing.Job × List (List ℚ)
abbrev argsEnc := encProd Sharing.jobEnc (encList (encList encRat))

def grid (z : Args) := Codec.common (z.2.flatten.map fun q => (z.1.2.2.1:ℚ)*q)

def tag (z : Args) (i : ℕ) : Marks.Tagged :=
  (i,Codec.numerator z.1.2.2.1 (z.1.2.2.2.2.getD i 0),[])

def query (z : Args) (i : ℕ) : Offer.Data :=
  let x := z.1.1
  let v := z.1.2.1
  let den := (tag z i).2.1 * grid z
  let costs := (z.2.getD i []).map fun q => (Codec.numerator (z.1.2.2.1 * grid z) q : ℤ)
  (Offer.sep (x,v),den,1 + (Sharing.fresh x v).length + edges x.1,den.size,costs)

def item (s : Purchase.Solver) (z : Args) (i : ℕ) :=
  Purchase.block z.1 (tag z i) (s (query z i))

def run (s : Purchase.Solver) (z : Args) : Compress.Table :=
  Purchase.collect ((List.range z.2.length).flatMap (item s z))

def n : History.Bill := fun x _ => Purchase.width x * Purchase.width x

def b : History.Bill := fun x _ =>
  let w := Purchase.width x
  JointLP.bits w w w + w * (w * w)

noncomputable section
variable {I : Input} {D : Law (RealPiece I)} {t : Compress.Table}

def parents (u : Codec.View (realOrder I) D t) : Local.Law (Fin D.support.card × Unit) where
  ι := Fin D.support.card
  mass i := D.p (u.order i).val
  out i := (i,())
  nonneg i := D.nonneg (u.order i).val
  total := (Codec.sum_support D u.order D.p (fun _ h => h)).trans D.total

def Output (v : Raw.Vertices I) (u : Codec.View (realOrder I) D t)
    (a : Allocation.Prepared) (d : ℕ) (q : Fin D.support.card → Sharing.Count I v → ℚ)
    (table : Compress.Table) : Prop :=
  Trace.SharedBound (n (context I.raw) a) (b (context I.raw) a) d table ∧
  ∃ K : Fin D.support.card → Local.Law (Finset (Sharing.Count I v)),
    (∀ i l, (K i).prob (fun S => l ∈ S) ≤ (q i l : ℝ) / D.p (u.order i).val) ∧
    (∀ i e, min (Local.load (Offer.path I v) (fun l => (q i l : ℝ) / D.p (u.order i).val) e) 1 ≤
      (K i).prob (fun S => Local.Hits (Offer.path I v) S e)) ∧
    Nonempty (Codec.View (realOrder I)
      (JointBuy.buy (fun i => (u.order i).val) (parents u) K (Sharing.piece I v)) table)

end
end WTAP.Frontier.ExactBatch
