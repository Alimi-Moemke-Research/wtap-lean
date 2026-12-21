module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
public import Uniform.Frontier.Repair

@[expose] public section

/-!
Cost of ranking, splitting and collecting the positive rows in one
repair. Each position reads its predecessors from the original table.
-/
namespace WTAP.Frontier.Repair
open WTAP.Time Compress Turing.MultiTapeTM ComputableInPolyTime

variable {γ : Type} {src : γ ↪ Tape} {rs : γ → List Tape} {seg k : γ → Tape}
    {r : γ → List ℕ} {w u : γ → List ℚ} {i : γ → ℕ} {b : γ → ℚ}
    {a : γ → Event} {t : γ → Table}

theorem hits_time (hr : ComputableInPolyTime rs src keysEnc)
    (hs : ComputableInPolyTime seg src keyEnc) (hk : ComputableInPolyTime k src keyEnc) :
    ComputableInPolyTime (fun x => hits (rs x) (seg x) (k x)) src encUnary := by
  have p := fst src encUnary
  have j := snd src encUnary
  have test := bool_not.comp (Masks.miss_time.comp
    ((listGetDWithInput (hr.comp p) j []).prod (hk.comp p)))
  have ok := bool_and.comp ((listGetDWithInput (hs.comp p) j false).prod test)
  exact (length_list encUnary).comp (filterWithInput (test := fun x j =>
    (seg x).getD j false && !Masks.miss ((rs x).getD j []) (k x))
    (range.comp ((length_list keyEnc).comp hr)) ok)

theorem priority_time (hr : ComputableInPolyTime rs src keysEnc)
    (hs : ComputableInPolyTime seg src keyEnc) (ht : ComputableInPolyTime t src tableEnc) :
    ComputableInPolyTime (fun x => priority (rs x) (seg x) (t x).1) src Raw.scoresEnc := by
  have p := fst src keyEnc
  exact Raw.ranks_time.comp (mapWithInput (f := fun x => hits (rs x) (seg x)) ht.fst'
    (hits_time (hr.comp p) (hs.comp p) (snd _ _)))

theorem before_time (hr : ComputableInPolyTime r src Raw.scoresEnc)
    (hw : ComputableInPolyTime w src wEnc) (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => before (r x) (w x) (i x)) src encRat := by
  have p := fst src encUnary
  have j := snd src encUnary
  have lt := unary_lt.comp ((listGetDWithInput (hr.comp p) j 0).prod
    ((listGetDWithInput hr hi 0).comp p))
  exact rat_sum.comp (listTabulate (g := fun x j =>
    if decide ((r x).getD j 0 < (r x).getD (i x) 0) then (w x).getD j 0 else 0)
    ((length_list encRat).comp hw) (lt.ite (listGetDWithInput (hw.comp p) j 0) (const 0)))

theorem portion_time (hr : ComputableInPolyTime r src Raw.scoresEnc)
    (hw : ComputableInPolyTime w src wEnc) (hb : ComputableInPolyTime b src encRat)
    (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => portion (r x) (w x) (b x) (i x)) src encRat := by
  have left := rat_sub' hb (before_time hr hw hi)
  have cut := (rat_le' (const 0) left).ite left (const 0)
  have cap := listGetDWithInput hw hi 0
  simpa only [portion,min_def,max_def,decide_eq_true_eq] using
    (rat_le' cap cut).ite cap cut

theorem moves_time (hr : ComputableInPolyTime rs src keysEnc)
    (ha : ComputableInPolyTime a src eventEnc) (ht : ComputableInPolyTime t src tableEnc) :
    ComputableInPolyTime (fun x => moves (rs x) (a x) (t x)) src wEnc := by
  have p := fst src encUnary
  have rank := priority_time hr ha.snd'.fst' ht
  exact listTabulate (g := fun x =>
    portion (priority (rs x) (a x).2.1 (t x).1) (t x).2 (a x).2.2)
    ((length_list encRat).comp ht.snd') (portion_time (rank.comp p) (ht.snd'.comp p)
      (ha.snd'.snd'.comp p) (snd _ _))

theorem rest_time (hw : ComputableInPolyTime w src wEnc) (hu : ComputableInPolyTime u src wEnc) :
    ComputableInPolyTime (fun x => rest (w x) (u x)) src wEnc := by
  have p := fst src encUnary
  have j := snd src encUnary
  exact listTabulate (g := fun x j => (w x).getD j 0 - (u x).getD j 0)
    ((length_list encRat).comp hw)
    (rat_sub' (listGetDWithInput (hw.comp p) j 0) (listGetDWithInput (hu.comp p) j 0))

theorem inserted_time (hi : ComputableInPolyTime i src encUnary)
    (ht : ComputableInPolyTime t src tableEnc) :
    ComputableInPolyTime (fun x => (t x).1.map (insertBit (i x))) src keysEnc :=
  mapWithInput (f := fun x => insertBit (i x)) ht.fst'
    (listSetWithInput encBool (snd _ _) (hi.comp (fst _ _)) (const true))

theorem balance_time (hi : ComputableInPolyTime i src encUnary)
    (ht : ComputableInPolyTime t src tableEnc) (hu : ComputableInPolyTime u src wEnc)
    (hk : ComputableInPolyTime k src keyEnc) :
    ComputableInPolyTime (fun x => balance (i x) (t x) (u x) (k x)) src encRat := by
  have left := ht.fst'.prod (rest_time ht.snd' hu)
  have right := (inserted_time hi ht).prod hu
  exact rat_add' (Codec.massAt_time.comp (left.prod hk)) (Codec.massAt_time.comp (right.prod hk))

theorem buy_time (hi : ComputableInPolyTime i src encUnary)
    (ht : ComputableInPolyTime t src tableEnc) (hu : ComputableInPolyTime u src wEnc) :
    ComputableInPolyTime (fun x => buy (i x) (t x) (u x)) src tableEnc := by
  have all := ((listAppend keyEnc).comp (ht.fst'.prod (inserted_time hi ht))).dedup
  have p := fst src keyEnc
  have mass := balance_time (hi.comp p) (ht.comp p) (hu.comp p) (snd _ _)
  have ks := filterWithInput (test := fun x k => decide (0 < balance (i x) (t x) (u x) k))
    all (rat_lt' (const 0) mass)
  exact ks.prod (mapWithInput (f := fun x => balance (i x) (t x) (u x)) ks mass)

theorem step_time (hr : ComputableInPolyTime rs src keysEnc)
    (ha : ComputableInPolyTime a src eventEnc) (ht : ComputableInPolyTime t src tableEnc) :
    ComputableInPolyTime (fun x => step (rs x) (a x) (t x)) src tableEnc :=
  buy_time ha.fst' ht (moves_time hr ha ht)

#print axioms step_time
end WTAP.Frontier.Repair
