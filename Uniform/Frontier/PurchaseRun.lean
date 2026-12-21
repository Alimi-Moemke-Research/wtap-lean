module

public import Uniform.Frontier.PurchaseCollect
public import Uniform.Frontier.OfferChoice

@[expose] public section

/-!
For each cell, expand the fresh mask back to the full portion order
and take its union with the old mask. Multiplying the two integer
masses uses only the grid of the visit and the local denominator.
-/
namespace WTAP.Frontier.Purchase
open WTAP.Time Compress Trimming Turing.MultiTapeTM ComputableInPolyTime

def positions (x : Offer.Task) :=
  (List.range x.1.2.2.length).map fun i =>
    (Sharing.fresh x.1 x.2).map fun a => decide (i = a.2)

def unite (a b : Tape) := (a.zip b).map fun r => r.1 || r.2

def expanded (z : Sharing.Job) (c : Marks.Tagged) (k : Tape) :=
  unite (z.2.2.2.1.getD c.1 []) (Codec.imageMask (positions (z.1,z.2.1)) k)

def fraction (d a m : ℕ) (b : ℤ) : ℚ := (a:ℚ) / d * ((b:ℚ) / m)

def block (z : Sharing.Job) (c : Marks.Tagged) (r : Output) : Rows :=
  r.2.map fun y => (expanded z c y.1, fraction z.2.2.1 c.2.1 r.1 y.2)

def answer (s : Solver) (z : Sharing.Job) (c : Marks.Tagged) :=
  s (Offer.query (z.1,z.2.1) c)

def batch (s : Solver) (z : Sharing.Job) (l : List Marks.Tagged) :=
  l.flatMap fun c => block z c (answer s z c)

def run (s : Solver) (z : Sharing.Job) :=
  collect (batch s z (Sharing.tickets z))

theorem positions_time : ComputableInPolyTime positions Offer.taskEnc keysEnc := by
  have x := id' (encIn := Offer.taskEnc)
  have f := Sharing.fresh_time.comp (fst Offer.taskEnc encUnary)
  have i := (fst (encProd Offer.taskEnc encUnary) Sharing.itemEnc).snd'
  have r := (snd (encProd Offer.taskEnc encUnary) Sharing.itemEnc).snd'
  exact mapWithInput (f := fun x j => (Sharing.fresh x.1 x.2).map fun a => decide (j = a.2))
    (range.comp ((length_list Trimming.rowEnc).comp x.fst'.snd'.snd'))
    (mapWithInput (f := fun z a => decide (z.2 = a.2)) f (i.decide_eq' r))

theorem unite_time : ComputableInPolyTime (fun z : Tape × Tape => unite z.1 z.2)
    (encProd keyEnc keyEnc) keyEnc :=
  (ComputableInPolyTime.map bool_or).comp (zip encBool encBool)

abbrev pairEnc := encProd Sharing.jobEnc Marks.taggedEnc
abbrev entryEnc := encProd keyEnc encIntBin

theorem block_time :
    ComputableInPolyTime (fun x : (Sharing.Job × Marks.Tagged) × Output =>
      block x.1.1 x.1.2 x.2) (encProd pairEnc outputEnc) rowsEnc := by
  have p := fst (encProd pairEnc outputEnc) entryEnc
  have y := snd (encProd pairEnc outputEnc) entryEnc
  have z := p.fst'.fst'
  have c := p.fst'.snd'
  have old := listGetDWithInput z.snd'.snd'.snd'.fst' c.fst' []
  have pos := positions_time.comp (z.fst'.prod z.snd'.fst')
  have k := unite_time.comp (old.prod (Codec.imageMask_time.comp (pos.prod y.fst')))
  have a := rat_div.comp ((rat_natCast.comp c.snd'.fst').prod (rat_natCast.comp z.snd'.snd'.fst'))
  have b := rat_div.comp ((rat_intCast.comp y.snd').prod (rat_natCast.comp p.snd'.fst'))
  exact mapWithInput (f := fun (x : (Sharing.Job × Marks.Tagged) × Output) (y : Tape × ℤ) => (expanded x.1.1 x.1.2 y.1,
      fraction x.1.1.2.2.1 x.1.2.2.1 x.2.1 y.2))
    (snd pairEnc outputEnc).snd' (k.prod (rat_mul.comp (a.prod b)))

theorem run_time {s : Solver} (hs : ComputableInPolyTime s Offer.dataEnc outputEnc) :
    ComputableInPolyTime (run s) Sharing.jobEnc tableEnc := by
  have z := fst Sharing.jobEnc Marks.taggedEnc
  have a := hs.comp (Offer.query_time.comp ((z.fst'.prod z.snd'.fst').prod (snd _ _)))
  exact collect_time.comp (flatMapWithInput (f := fun z c => block z c (answer s z c))
    Sharing.tickets_time (block_time.comp ((id' (encIn := pairEnc)).prod a)))

#print axioms run_time
end WTAP.Frontier.Purchase
