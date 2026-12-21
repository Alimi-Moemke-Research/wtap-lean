module

public import Uniform.Frontier.ActiveRecord
public import Uniform.Frontier.Purchase

@[expose] public section

/-!
Recover the common denominator and integer numerators from the reversed
extraction history. The prefix preceding an entry in storage is exactly
the suffix whose factors multiply that entry in the recursive specification.
-/
namespace WTAP.Frontier.Active
open WTAP.Time Decomp Separator Turing.MultiTapeTM ComputableInPolyTime

private def multiplier (xs : List Entry) : ℤ := (xs.map fun e => e.2.2).prod

private def weighted (p : ℕ) (xs : List Entry) : List (Tape × ℤ) :=
  (xs.zipIdx.map fun r => (r.1.1.take p,r.1.2.1 * multiplier (xs.take r.2))).reverse

def finish (p : ℕ) (x : Point) (xs : List Entry) : Purchase.Output :=
  ((multiplier xs * x.1).toNat,weighted p xs)

private theorem multiplier_time :
    ComputableInPolyTime multiplier (encList entryEnc) encIntBin :=
  intBin_prod.comp (id' (encIn := entryEnc)).snd'.snd'.map

theorem finish_time : ComputableInPolyTime (fun z : ℕ × Point × List Entry => finish z.1 z.2.1 z.2.2)
    (encProd encUnary (encProd Separator.vectorEnc (encList entryEnc))) Purchase.outputEnc := by
  let src := encProd encUnary (encProd Separator.vectorEnc (encList entryEnc))
  have a := id' (encIn := src)
  have z := fst src (encProd entryEnc encUnary)
  have r := snd src (encProd entryEnc encUnary)
  have ds := multiplier_time.comp (listTakeWithInput z.snd'.snd' r.snd')
  have ns := (listTakeWithInput r.fst'.fst' z.fst').prod (intBin_mul' r.fst'.snd'.fst' ds)
  exact (intBin_toNat.comp (intBin_mul' (multiplier_time.comp a.snd'.snd') a.snd'.fst'.fst')).prod
    ((listReverse _).comp (mapWithInput
      (f := fun x j => (j.1.1.take x.1,j.1.2.1 * multiplier (x.2.2.take j.2)))
      ((zipIdx entryEnc).comp a.snd'.snd') ns))

private theorem weighted_append (p : ℕ) (xs : List Entry) (e : Entry) :
    weighted p (xs ++ [e]) = (e.1.take p,e.2.1 * multiplier xs) :: weighted p xs := by
  unfold weighted
  rw [List.zipIdx_append, List.map_append, List.reverse_append]
  simp only [Nat.zero_add,List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.map_nil,
    List.take_left,List.reverse_singleton,List.singleton_append]
  congr 2
  apply List.map_congr_left
  intro r hr
  rw [List.take_append_of_le_length (Nat.le_of_lt (List.snd_lt_of_mem_zipIdx hr))]

private theorem take_mask {p n : ℕ} (S : Finset (Fin p ⊕ Fin n)) :
    (mask finSumFinEquiv.symm S).take p = WTAP.Time.mask (outLab p) (forget S) := by
  unfold mask WTAP.Time.mask
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, forget, Finset.mem_filter, Finset.mem_univ, true_and]
  apply Iff.of_eq
  congr 1
  apply finSumFinEquiv.symm_apply_eq.mpr
  rfl

private theorem history_spec {p n : ℕ} (xs : List (Extract (Fin p ⊕ Fin n))) :
    multiplier (xs.reverse.map (pack finSumFinEquiv.symm)) =
      (xs.foldr Result.cons (result0 _)).factor ∧
    weighted p (xs.reverse.map (pack finSumFinEquiv.symm)) =
      (xs.foldr Result.cons (result0 _)).data.map fun t =>
        (WTAP.Time.mask (outLab p) (forget t.1),t.2) := by
  induction xs with
  | nil => simp [multiplier, weighted, result0]
  | cons e xs ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, weighted_append]
    constructor
    · simp [multiplier, pack] at ih ⊢
      rw [ih.1, mul_comm]
      rfl
    · rw [ih.1, ih.2]
      simp only [pack, take_mask, List.foldr_cons, Result.cons, List.map_cons]

theorem finish_spec {p n : ℕ} (x : Decomp.Data (Fin p ⊕ Fin n))
    (xs : List (Extract (Fin p ⊕ Fin n))) (c : ℕ) :
    finish p (Separator.vec finSumFinEquiv.symm x) (xs.reverse.map (pack finSumFinEquiv.symm)) =
      Purchase.code (Decomp.emit ((xs.foldr Result.cons (result0 _)),c) x) := by
  rw [finish, (history_spec xs).1, (history_spec xs).2]
  simp only [Purchase.code, Decomp.emit, Output.den, Separator.vec, List.map_map, Function.comp_def]

#print axioms finish_time
#print axioms finish_spec
end WTAP.Frontier.Active
