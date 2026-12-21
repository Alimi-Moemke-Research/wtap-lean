module

public import Uniform.Frontier.OfferCore

@[expose] public section

/-!
Cost of generating all local queries. The bit budget is computed by
measuring the grid in binary. Both dimensions count explicit list entries.
-/
namespace WTAP.Frontier.Offer
open WTAP.Time Trimming Turing.MultiTapeTM ComputableInPolyTime

theorem differences_time :
    ComputableInPolyTime differences taskEnc (encList (encList encIntBin)) := by
  have x := fst taskEnc encUnary
  have e := snd taskEnc encUnary
  have n := edges_time (id' (encIn := taskEnc)).fst'.fst'
  have p := fst (encProd taskEnc encUnary) encUnary
  have f := snd (encProd taskEnc encUnary) encUnary
  have dst := (Selection.arc_time x.fst' e).snd'
  have src := (Selection.arc_time (x.fst'.comp p) f).fst'
  have a := (e.comp p).decide_eq' f
  have b := bool_and.comp (((bool_not.comp (dst.decide_eq' x.snd')).comp p).prod
    (src.decide_eq' (dst.comp p)))
  exact listTabulate (g := fun (z : Task) i => (List.range (edges z.1.1)).map (signed z i)) n
    (listTabulate (g := fun z : Task × ℕ => signed z.1 z.2) (n.comp x)
      (intBin_sub' (a.ite (const 1) (const 0)) (b.ite (const 1) (const 0))))

theorem incidence_time : ComputableInPolyTime incidence taskEnc (encList Flow.maskEnc) := by
  have p := fst taskEnc Sharing.itemEnc
  have r := (snd taskEnc Sharing.itemEnc).fst'.snd'.snd'
  have e := snd (encProd taskEnc Sharing.itemEnc) encUnary
  have l := listGetDWithInput (r.fst'.snd'.comp (fst _ _)) e false
  have t := listGetDWithInput (r.snd'.fst'.snd'.comp (fst _ _)) e false
  exact mapWithInput
    (f := fun (z : Task) (r : Sharing.Item) => (List.range (edges z.1.1)).map (Events.fullBit r.1))
    Sharing.fresh_time
    (listTabulate (g := fun z : Task × Sharing.Item => Events.fullBit z.2.1)
      (edges_time p.fst'.fst') (bool_or.comp (l.prod t)))

theorem singletons_time :
    ComputableInPolyTime singletons encUnary (encList Flow.maskEnc) := by
  have e := snd encUnary encUnary
  exact listTabulate
    (g := fun n i => (List.range n).map fun j => decide (j = i)) id'
    (listTabulate (g := fun z j => decide (j = z.2))
      (fst encUnary encUnary) ((snd _ _).decide_eq' (e.comp (fst _ _))))

theorem sep_time : ComputableInPolyTime sep taskEnc Separator.inputEnc := by
  have n := edges_time (id' (encIn := taskEnc)).fst'.fst'
  have m := (listAppend Flow.maskEnc).comp (incidence_time.prod (singletons_time.comp n))
  exact n.prod (m.prod differences_time)

theorem grid_time : ComputableInPolyTime grid taskEnc encNat :=
  binary_mul' (const 100000) (id' (encIn := taskEnc)).fst'.snd'.fst'

theorem costs_time : ComputableInPolyTime (fun z : Task × List ℕ => costs z.1 z.2)
    (encProd taskEnc (encList encUnary)) (encList encIntBin) := by
  have x := fst taskEnc (encList encUnary)
  have f := (zip Sharing.itemEnc encUnary).comp ((Sharing.fresh_time.comp x).prod (snd _ _))
  have p := fst (encProd taskEnc (encList encUnary)) (encProd Sharing.itemEnc encUnary)
  have r := snd (encProd taskEnc (encList encUnary)) (encProd Sharing.itemEnc encUnary)
  have w := Profiles.pair_time.comp (p.fst'.fst'.prod r.fst'.fst')
  exact mapWithInput (f := fun (z : Task × List ℕ) (a : Sharing.Item × ℕ) => charge z.1 a.1 a.2) f
    (intBin_natCast.comp (binary_mul' r.fst'.fst'.snd'.fst' (listGetDWithInput w r.snd' 0)))

theorem query_time : ComputableInPolyTime (fun z : Task × Marks.Tagged => query z.1 z.2)
    (encProd taskEnc Marks.taggedEnc) dataEnc := by
  have x := fst taskEnc Marks.taggedEnc
  have d := grid_time.comp x
  have m := (length_list Sharing.itemEnc).comp (Sharing.fresh_time.comp x)
  have u := unary_add' (unary_add' (const 1) m) (edges_time x.fst'.fst')
  have w := costs_time.comp (x.prod (snd _ _).snd'.snd')
  exact (sep_time.comp x).prod (d.prod (u.prod ((binary_size.comp d).prod w)))

theorem issued_time : ComputableInPolyTime issued Sharing.jobEnc
    (encList (encProd Marks.taggedEnc dataEnc)) := by
  have x := fst Sharing.jobEnc Marks.taggedEnc
  have c := snd Sharing.jobEnc Marks.taggedEnc
  exact mapWithInput (f := fun (z : Sharing.Job) c => (c,query (z.1,z.2.1) c)) Sharing.tickets_time
    (c.prod (query_time.comp ((x.fst'.prod x.snd'.fst').prod c)))

#print axioms sep_time
#print axioms query_time
#print axioms issued_time
end WTAP.Frontier.Offer
