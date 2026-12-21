module

public import Run.BatchSpec

@[expose] public section

/-!
Cost of preparing all conditional queries, mapping the fresh masks to
the original piece indices and collecting one row per distinct outcome.
The support and denominator increments depend only on the context.
-/
namespace WTAP.Frontier.ExactBatch
open WTAP.Time Trimming Turing.MultiTapeTM ComputableInPolyTime

theorem grid_time : ComputableInPolyTime grid argsEnc encNat := by
  have z := id' (encIn := argsEnc)
  have f := (flatten encRat).comp z.snd'
  have d := rat_natCast.comp z.fst'.snd'.snd'.fst'
  exact Codec.common_time.comp (mapWithInput
    (f := fun z q => (z.1.2.2.1:ℚ)*q) f
    (rat_mul.comp ((d.comp (fst argsEnc encRat)).prod (snd _ _))))

theorem tag_time : ComputableInPolyTime (fun z : Args × ℕ => tag z.1 z.2)
    (encProd argsEnc encUnary) Marks.taggedEnc := by
  have z := (fst argsEnc encUnary).fst'
  have i := snd argsEnc encUnary
  have a := Codec.numerator_time z.snd'.snd'.fst' (listGetDWithInput z.snd'.snd'.snd'.snd' i 0)
  exact i.prod (a.prod (const []))

theorem query_time : ComputableInPolyTime (fun z : Args × ℕ => query z.1 z.2)
    (encProd argsEnc encUnary) Offer.dataEnc := by
  have z := fst argsEnc encUnary
  have i := snd argsEnc encUnary
  have k := grid_time.comp z
  have d := binary_mul' tag_time.snd'.fst' k
  have g := binary_mul' z.fst'.snd'.snd'.fst' k
  have task := z.fst'.fst'.prod z.fst'.snd'.fst'
  have m := (length_list Sharing.itemEnc).comp (Sharing.fresh_time.comp task)
  have u := unary_add' (unary_add' (const 1) m) (edges_time z.fst'.fst'.fst')
  have cs := mapWithInput
    (f := fun (z : Args × ℕ) (q : ℚ) =>
      (Codec.numerator (z.1.1.2.2.1 * grid z.1) q : ℤ))
    (listGetDWithInput z.snd' i [])
    (intBin_natCast.comp (Codec.numerator_time (g.comp (fst _ _)) (snd _ _)))
  exact (Offer.sep_time.comp task).prod (d.prod (u.prod ((binary_size.comp d).prod cs)))

theorem run_time {s : Purchase.Solver}
    (ht : ComputableInPolyTime s Offer.dataEnc Purchase.outputEnc) :
    ComputableInPolyTime (run s) argsEnc Compress.tableEnc := by
  have ind := range.comp ((length_list (encList encRat)).comp (id' (encIn := argsEnc)).snd')
  have z := (fst argsEnc encUnary).fst'
  have a := (z.prod tag_time).prod (ht.comp query_time)
  exact Purchase.collect_time.comp (flatMapWithInput (f := item s) ind
    (Purchase.block_time.comp a))

theorem n_time : History.Affordable n :=
  (unary_mul' Purchase.width_time Purchase.width_time).comp (fst contextEnc Allocation.preparedEnc)

theorem b_time : History.Affordable b := by
  have w := Purchase.width_time
  have ww := unary_mul' w w
  have v := unary_add' (unary_add' ww (unary_add' ww (unary_add' ww (unary_add' w w)))) (const 1)
  exact (unary_add' ((unary_pow 2).comp v) (unary_mul' w ww)).comp
    (fst contextEnc Allocation.preparedEnc)

#print axioms run_time
#print axioms b_time
end WTAP.Frontier.ExactBatch
