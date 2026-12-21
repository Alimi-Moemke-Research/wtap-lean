module

public import Uniform.Frontier.OptimizeInputRead
public import Uniform.Frontier.CostInput

@[expose] public section

/-!
Pass the optimizer's vector to the rounding and selection algorithm.
The vertex and edge records remain unchanged. The link records now carry
the new coordinates, and the original costs form a separate suffix.
-/
namespace WTAP.Frontier.Optimize
open WTAP.Time Raw

private def writeEnds (n : ℕ) (p : Ends) : Tape :=
  word (digits n) p.1 ++ word (digits n) p.2

private def writeRat (q : ℚ) : Tape :=
  field q.num.natAbs ++ field q.den

def pack (z : Raw.Data × List ℚ) : Tape :=
  let d := z.1
  let ls := d.2.2.2.2
  unary d.1 ++ unary d.2.1 ++ unary d.2.2.1 ++
    d.2.2.2.1.flatMap (writeEnds d.1) ++
    (ls.zip z.2).flatMap (fun p => writeEnds d.1 p.1.1 ++ writeRat p.2) ++
    ls.flatMap (fun p => writeRat p.2)

private theorem zip_ofFn {α β : Type} {n : ℕ} (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn fun i => (f i,g i) := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_zip,List.getElem_ofFn,List.getElem_ofFn,List.getElem_ofFn]

theorem pack_spec (I : Instance) (r : Fin I.l → ℚ) (hr : Cut I.path (fun j => (r j : ℝ))) :
    pack (data I,List.ofFn r) = (I.attach r hr).raw ++ Selection.Rational.encode I.c := by
  simp only [pack,data,zip_ofFn,List.flatMap_def,List.map_ofFn,Function.comp_def,
    writeEnds,writeRat,Input.raw,Instance.attach,Input.edge,label,Selection.Rational.encode,
    concat,List.append_assoc]

open Turing.MultiTapeTM ComputableInPolyTime Compress

private theorem append_time {α : Type} {src : α ↪ Tape} {f g : α → Tape}
    (hf : ComputableInPolyTime f src keyEnc) (hg : ComputableInPolyTime g src keyEnc) :
    ComputableInPolyTime (fun x => f x ++ g x) src keyEnc :=
  (listAppend encBool).comp (hf.prod hg)

private theorem writeEnds_time : ComputableInPolyTime (fun x : ℕ × Ends => writeEnds x.1 x.2)
    (encProd encUnary endsEnc) keyEnc := by
  have k := Codec.digits_time.comp (unary_to_binary.comp (fst encUnary endsEnc))
  have p := snd encUnary endsEnc
  exact append_time (Codec.word_time k p.fst') (Codec.word_time k p.snd')

private theorem writeRat_time : ComputableInPolyTime writeRat encRat keyEnc :=
  append_time (Codec.field_time.comp (intBin_natAbs.comp rat_num)) (Codec.field_time.comp rat_den)

theorem pack_time : ComputableInPolyTime pack (encProd dataEnc wEnc) encBits := by
  have d := fst dataEnc wEnc
  have ls := d.snd'.snd'.snd'.snd'
  have head := append_time (append_time (Codec.unary_time.comp d.fst')
    (Codec.unary_time.comp d.snd'.fst')) (Codec.unary_time.comp d.snd'.snd'.fst')
  have es := flatMapWith writeEnds_time d.fst' d.snd'.snd'.snd'.fst'
  have pairs := (zip linkEnc encRat).comp (ls.prod (snd _ _))
  have p := snd encUnary (encProd linkEnc encRat)
  have links := flatMapWith (append_time (writeEnds_time.comp ((fst _ _).prod p.fst'.fst'))
    (writeRat_time.comp p.snd')) d.fst' pairs
  have costs := flatMapWithInput (f := fun _ p => writeRat p.2) ls
    (writeRat_time.comp (snd _ _).snd')
  exact (bits_encList_polyTime encBool).2.comp
    (append_time (append_time (append_time head es) links) costs)

#print axioms pack_spec
#print axioms pack_time
end WTAP.Frontier.Optimize
