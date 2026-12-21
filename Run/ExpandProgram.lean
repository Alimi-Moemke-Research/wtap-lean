module

public import Run.ExpandInput
public import Uniform.Frontier.OptimizeInputPack
public import Uniform.Frontier.LayoutTime

@[expose] public section

/-! A bit program for the comb construction and its exact table interpretation.
All counts are unary, endpoint fields are binary, and costs on chain links
are zero. The machine is total on arbitrary bit strings. -/
namespace WTAP.Frontier.Expand
open Time Time.Selection.Rational Turing.MultiTapeTM ComputableInPolyTime

def chain (e p : ℕ) : Raw.Ends :=
  let a := p % e + (e+1)*(p/e)
  (a,a+1)

def place (e i : ℕ) (p : Raw.Ends) : Raw.Ends :=
  (i+1 + (e+1)*p.1,(e+1)*p.2)

def keep (e : ℕ) (p : Raw.Ends) : Raw.Ends :=
  ((e+1)*p.1,(e+1)*p.2)

def chainList (n e : ℕ) := (List.range (n*e)).map (chain e)

def edgeList (e : ℕ) (a : Raw.Edges) :=
  (List.range e).map fun i => place e i (a.getD i (0,0))

def tables (n e l : ℕ) (a b : Raw.Edges) (q c : List ℚ) : Raw.Data × List ℚ :=
  let chains := chainList n e
  ((n*(e+1),e+n*e,l+n*e,
    edgeList e a ++ chains,
    (b.map (keep e)).zip c ++ chains.map (fun p => (p,0))),
    q ++ List.replicate (n*e) (1:ℚ))

def convert (x : Tape) : Tape :=
  let d := Raw.parse x
  let y := Raw.layout d.1
  let c := (Cost.costs d.1.2.2.1 d.2).1
  Optimize.pack (tables d.1.1 d.1.2.1 d.1.2.2.1 y.2.1 y.2.2.1 y.2.2.2.1 c)

private theorem chain_time : ComputableInPolyTime (fun z : ℕ × ℕ => chain z.1 z.2)
    (encProd encUnary encUnary) Raw.endsEnc := by
  have e := fst encUnary encUnary
  have p := snd encUnary encUnary
  have x := unary_add' (unary_mod' p e) (unary_mul' (unary_add' e (const 1)) (unary_div' p e))
  exact (unary_to_binary.comp x).prod (unary_to_binary.comp (unary_add' x (const 1)))

private theorem edgeList_time : ComputableInPolyTime
    (fun z : ℕ × Raw.Edges => edgeList z.1 z.2)
    (encProd encUnary (encList Raw.rankedEnc)) (encList Raw.endsEnc) := by
  have z := fst (encProd encUnary (encList Raw.rankedEnc)) encUnary
  have i := snd (encProd encUnary (encList Raw.rankedEnc)) encUnary
  have p := listGetDWithInput z.snd' i (0,0)
  have size := unary_add' z.fst' (const 1)
  have x := unary_add' (unary_add' i (const 1)) (unary_mul' size p.fst')
  have y := unary_mul' size p.snd'
  exact listTabulate (g := fun w : ℕ × Raw.Edges => fun j =>
    place w.1 j (w.2.getD j (0,0))) (fst _ _)
    ((unary_to_binary.comp x).prod (unary_to_binary.comp y))

private theorem keep_time : ComputableInPolyTime (fun z : ℕ × Raw.Ends => keep z.1 z.2)
    (encProd encUnary Raw.rankedEnc) Raw.endsEnc := by
  have size := unary_add' (fst encUnary Raw.rankedEnc) (const 1)
  have p := snd encUnary Raw.rankedEnc
  exact (unary_to_binary.comp (unary_mul' size p.fst')).prod
    (unary_to_binary.comp (unary_mul' size p.snd'))

theorem convert_time : ComputableInPolyTime convert encBits encBits := by
  have d := Raw.parse_time
  have y := Raw.layout_time.comp d.fst'
  have n := d.fst'.fst'
  have e := d.fst'.snd'.fst'
  have l := d.fst'.snd'.snd'.fst'
  have h := unary_mul' n e
  have c := (Cost.costs_time.comp (l.prod d.snd')).fst'
  have ch := mapWith (f := fun z : ℕ × ℕ => chain z.1 z.2) chain_time e (range.comp h)
  have es := (listAppend Raw.endsEnc).comp ((edgeList_time.comp (e.prod y.snd'.fst')).prod ch)
  have ls := mapWith (f := fun z : ℕ × Raw.Ends => keep z.1 z.2)
    keep_time e y.snd'.snd'.fst'
  have aux := (ComputableInPolyTime.map ((id' (encIn := Raw.endsEnc)).prod
    (const (encOut := encRat) 0))).comp ch
  have allLinks := (listAppend Raw.linkEnc).comp (((zip Raw.endsEnc encRat).comp
    (ls.prod c)).prod aux)
  have xs := (listAppend encRat).comp (y.snd'.snd'.snd'.fst'.prod (replicate h (const 1)))
  have v := unary_mul' n (unary_add' e (const 1))
  have allData := v.prod ((unary_add' e h).prod ((unary_add' l h).prod (es.prod allLinks)))
  exact Optimize.pack_time.comp (allData.prod xs)

end WTAP.Frontier.Expand
