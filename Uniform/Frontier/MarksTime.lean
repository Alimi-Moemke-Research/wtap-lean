module

public import Uniform.Frontier.Marks

@[expose] public section

/-!
Cost of the simultaneous mark refinement. All arithmetic on mass uses
binary naturals. The only unary counts are row and mark addresses.
-/
namespace WTAP.Frontier.Marks
open Turing.MultiTapeTM ComputableInPolyTime

abbrev rowEnc := encList encNat
abbrev inputEnc := encProd encNat (encList rowEnc)
abbrev cellEnc := encProd encNat (encList encUnary)

theorem ends_time : ComputableInPolyTime ends rowEnc rowEnc := by
  have p := fst rowEnc encUnary
  have i := snd rowEnc encUnary
  exact listTabulate (g := fun r j => cut r (j+1)) (length_list encNat)
    (binary_sum.comp (listTakeWithInput p (unary_succ.comp i)))

theorem bounds_time : ComputableInPolyTime bounds inputEnc rowEnc := by
  have z := id' (encIn := inputEnc)
  have ps := flatMapWithInput (f := fun _ => ends) z.snd' (ends_time.comp (snd _ _))
  have all := (cons encNat).comp (z.fst'.prod ps)
  exact ((ComputableInPolyTime.filter (binary_lt' (const 0) (id' (encIn := encNat)))).comp all).dedup

theorem mark_time : ComputableInPolyTime (fun z : ℕ × List ℕ => mark z.2 z.1)
    (encProd encNat rowEnc) encUnary := by
  have b := fst encNat rowEnc
  have ps := ends_time.comp (snd encNat rowEnc)
  exact (length_list encNat).comp (filterWithInput (test := fun z a => decide (a < z.1))
    ps (binary_lt' (snd _ _) (b.comp (fst _ _))))

theorem cell_time : ComputableInPolyTime (fun z : Input × ℕ => cell z.1 z.2)
    (encProd inputEnc encNat) cellEnc := by
  have t := fst inputEnc encNat
  have b := snd inputEnc encNat
  have ps := filterWithInput (test := fun z a => decide (a < z.2)) (bounds_time.comp t)
    (binary_lt' (snd _ _) (b.comp (fst _ _)))
  exact (binary_sub' b (Trimming.maximum_time.comp ps)).prod
    (mapWith (f := fun z : ℕ × List ℕ => mark z.2 z.1) mark_time b t.snd')

theorem run_time : ComputableInPolyTime run inputEnc (encList cellEnc) :=
  mapWithInput (f := cell) bounds_time cell_time

#print axioms run_time
end WTAP.Frontier.Marks
