module

public import Uniform.Frontier.Placement

@[expose] public section

/-!
Each cut is a polynomial number of integer comparisons and sums.
The two recursions are over fixed lists, so induction gives a single
machine independent of the number and sizes of the old atoms.
-/
namespace WTAP.Frontier.Placement
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Time

variable {γ : Type} {src : γ ↪ Tape} {x k y v : γ → Vec} {i b : γ → ℕ}

theorem prior_time (hx : ComputableInPolyTime x src vecEnc)
    (hk : ComputableInPolyTime k src Raw.scoresEnc)
    (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun z => prior (x z) (k z) (i z)) src encNat := by
  have p := fst src encUnary
  have j := snd src encUnary
  have h := unary_lt.comp ((listGetDWithInput (hk.comp p) j 0).prod
    ((listGetDWithInput hk hi 0).comp p))
  exact binary_sum.comp (listTabulate (g := fun z l =>
    if decide ((k z).getD l 0 < (k z).getD (i z) 0) then (x z).getD l 0 else 0)
    ((length_list encNat).comp hx) (h.ite (listGetDWithInput (hx.comp p) j 0) (const 0)))

theorem fill_time (hx : ComputableInPolyTime x src vecEnc)
    (hk : ComputableInPolyTime k src Raw.scoresEnc)
    (hb : ComputableInPolyTime b src encNat) :
    ComputableInPolyTime (fun z => fill (x z) (k z) (b z)) src vecEnc := by
  have p := fst src encUnary
  have j := snd src encUnary
  exact listTabulate (g := fun z l => min ((x z).getD l 0) (b z - prior (x z) (k z) l))
    ((length_list encNat).comp hx) (ScheduleData.min_time (listGetDWithInput (hx.comp p) j 0)
      (binary_sub' (hb.comp p) (prior_time (hx.comp p) (hk.comp p) j)))

theorem spare_time (hx : ComputableInPolyTime x src vecEnc)
    (hy : ComputableInPolyTime y src vecEnc)
    (hv : ComputableInPolyTime v src vecEnc) :
    ComputableInPolyTime (fun z => spare (x z) (y z) (v z)) src vecEnc := by
  have p := fst src encUnary
  have j := snd src encUnary
  exact listTabulate (g := fun z l => (x z).getD l 0 - ((y z).getD l 0 + (v z).getD l 0))
    ((length_list encNat).comp hx) (binary_sub' (listGetDWithInput (hx.comp p) j 0)
      (binary_add' (listGetDWithInput (hy.comp p) j 0) (listGetDWithInput (hv.comp p) j 0)))

theorem residual_time (hx : ComputableInPolyTime x src vecEnc)
    (hy : ComputableInPolyTime y src vecEnc) :
    ComputableInPolyTime (fun z => residual (x z) (y z)) src vecEnc := by
  have p := fst src encUnary
  have j := snd src encUnary
  exact listTabulate (g := fun z l => (x z).getD l 0 - (y z).getD l 0)
    ((length_list encNat).comp hx) (binary_sub' (listGetDWithInput (hx.comp p) j 0)
      (listGetDWithInput (hy.comp p) j 0))

theorem slice_time (s : Finset Bin) (a : Bin) :
    ComputableInPolyTime (slice s a) frameEnc vecEnc := by
  have z := id' (encIn := frameEnc)
  have f := z.snd'.fst'
  have r := z.snd'.snd'
  have y := fill_time f r.fst' (binary_mul' (const (quota ahead s a)) z.fst')
  have v := fill_time f r.snd' (binary_mul' (const (quota behind s a)) z.fst')
  exact fill_time (spare_time f y v) r.fst' z.fst'

theorem next_time (s : Finset Bin) (a : Bin) :
    ComputableInPolyTime (next s a) frameEnc frameEnc := by
  have z := id' (encIn := frameEnc)
  exact z.fst'.prod ((residual_time z.snd'.fst' (slice_time s a)).prod z.snd'.snd')

theorem column_time (js : List Bin) :
    ComputableInPolyTime (fun z : Frame × ℕ => column js z.1 z.2)
      (encProd frameEnc encUnary) vecEnc := by
  induction js with
  | nil => exact const []
  | cons a js ih =>
    let s := (a :: js).toFinset
    have z := fst frameEnc encUnary
    have j := snd frameEnc encUnary
    have h := (j.decide_eq' (const a.val)).ite ((slice_time s a).comp z)
      (ih.comp (((next_time s a).comp z).prod j))
    exact h.of_enc_eq (by intro w; simp [column,s])

theorem frame_time : ComputableInPolyTime frame dataEnc frameEnc := by
  have z := id' (encIn := dataEnc)
  exact (binary_div' z.fst' (const 24)).prod
    (z.snd'.fst'.prod (z.snd'.snd'.fst'.prod z.snd'.snd'.snd'.fst'))

theorem pack_time (js : List Bin) :
    ComputableInPolyTime (pack js) dataEnc (encList vecEnc) := by
  have p := fst dataEnc encUnary
  have q := fst (encProd dataEnc encUnary) encUnary
  have c := (column_time js).comp ((frame_time.comp (p.comp q)).prod (snd _ _))
  have g := listGetDWithInput c ((snd dataEnc encUnary).comp q) 0
  exact listTabulate (g := fun z o =>
    (List.range 24).map fun j => (column js (frame z) j).getD o 0)
    ((length_list encNat).comp (id' (encIn := dataEnc)).snd'.fst')
    (listTabulate (g := fun z : Data × ℕ => fun j => (column js (frame z.1) j).getD z.2 0)
      (const 24) g)

theorem dispatch_time (ps : List Vec) :
    ComputableInPolyTime (dispatch ps) dataEnc (encList vecEnc) := by
  induction ps with
  | nil => exact const []
  | cons p ps ih =>
    have h := ((id' (encIn := dataEnc)).snd'.snd'.snd'.snd'.decide_eq' (const p)).ite
      (pack_time (bins p)) ih
    exact h.of_enc_eq (by intro w; simp [dispatch])

theorem run_time : ComputableInPolyTime run dataEnc (encList vecEnc) :=
  dispatch_time profiles

#print axioms run_time
end WTAP.Frontier.Placement
