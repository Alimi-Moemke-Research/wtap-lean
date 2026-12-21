module

public import Uniform.Frontier.EventsRows
public import Uniform.Frontier.RealChoiceInput
public import Uniform.Frontier.RealSchedulesArms

@[expose] public section

/-!
Select a single complementary pair of sharing profiles for each portion.
The LP bonus table alone does not distinguish a light arm paired with the
heavy arm from two light arms. The full arm masks resolve that choice.
-/
namespace WTAP.Frontier.Profiles
open WTAP.Time Schedule.Choice Trimming Price Branch
open Turing.MultiTapeTM ComputableInPolyTime

def side (b : Fin 16) (a c : Bool) : Branch.Row :=
  if a then .heavy b else if c then .light b else .same b

def maskOf (r : Trimming.Row) (j : Bool) :=
  if j then r.2.2.2.1.2 else r.2.2.1.2

def binProfiles (a c : Bool) := List.ofFn fun b : Fin 16 => profile (side b a c)

def pair (x : Context) (r : Trimming.Row) : List ℕ :=
  let v := r.2.2.1.1
  let e := Selection.winner x v
  let k := Selection.index x.2.1 (Selection.load x v e)
  let a := (maskOf r false).getD e false
  let c := (maskOf r true).getD e false
  if decide (e < edges x.1) then (binProfiles a c).getD k []
  else profile .base

theorem profiles_time : ComputableInPolyTime (fun z : Bool × Bool => binProfiles z.1 z.2)
    (encProd encBool encBool) (encList ScheduleData.curveEnc) := by
  have a := fst encBool encBool
  have c := snd encBool encBool
  have eq : (fun z : Bool × Bool => binProfiles z.1 z.2) = fun z =>
      if z.1 then (if z.2 then binProfiles true true else binProfiles true false)
      else (if z.2 then binProfiles false true else binProfiles false false) := by
    funext ⟨i,j⟩
    cases i <;> cases j <;> rfl
  rw [eq]
  exact a.ite
    (c.ite (const (binProfiles true true)) (const (binProfiles true false)))
    (c.ite (const (binProfiles false true)) (const (binProfiles false false)))

theorem pair_time : ComputableInPolyTime (fun z : Context × Trimming.Row => pair z.1 z.2)
    (encProd contextEnc rowEnc) ScheduleData.curveEnc := by
  have x := fst contextEnc rowEnc
  have r := (snd contextEnc rowEnc).snd'.snd'
  have v := r.fst'.fst'
  have e := Selection.winner_time x v
  have k := Selection.index_time x.snd'.fst' (Selection.load_time x v e)
  have a := listGetDWithInput r.fst'.snd' e false
  have c := listGetDWithInput r.snd'.fst'.snd' e false
  have t := unary_lt.comp (e.prod (edges_time x.fst'))
  exact t.ite (listGetDWithInput (profiles_time.comp (a.prod c)) k []) (const (profile .base))

noncomputable section
variable (I : Input) (p : RealPiece I)
abbrev A := Events.pieceArms I
abbrev atBirth := (A I).birth p

def marked (j : Bool) (e : Fin I.e) :=
  (maskOf (Events.row I p) j).getD e.val false

theorem marked_iff (j : Bool) (e : Fin I.e) :
    marked I p j e = true ↔ (A I).w p j e ≠ 0 := by
  have h : maskOf (Events.row I p) j = (slot I (realLabel I p) (false,j)).2 := by
    cases j <;> rfl
  rw [marked,h,realSlot,ScheduleData.mask_mem]
  simp [Geometry.seg,Geometry.fullArm,A,Events.pieceArms,Geometry.arms]

def which (v : Raw.Vertices I) :=
  (scan (fun j => decide ((table I).D < 2 * Selection.old I v j)) (List.finRange I.e)).1

def binAt (v : Raw.Vertices I) (e : Fin I.e) :=
  (bin (table I).D (Selection.old I v e)).1

def chosen (j : Bool) : Branch.Row :=
  match which I (atBirth I p) with
  | none => .base
  | some e => side (binAt I (atBirth I p) e) (marked I p j e) (marked I p (!j) e)

theorem source {v : Raw.Vertices I} {e : Fin I.e} (h : which I v = some e) :
    (Raw.tree I).src e = v := by
  rw [which,(scan_spec _ _).1] at h
  have he := List.find?_some h
  rw [decide_eq_true_eq] at he
  by_contra hn
  simp [Selection.old,hn] at he

theorem pair_spec : pair (context I.raw) (Events.row I p) = profile (chosen I p false) := by
  have hb : (Events.row I p).2.2.1.1 = (atBirth I p).val := by
    change (slot I (realLabel I p) (false,false)).1 = _
    rw [realSlot]
    rfl
  have hw : Selection.winner (context I.raw) (atBirth I p).val =
      ((which I (atBirth I p)).map Fin.val).getD I.e := Selection.winner_spec _ _
  simp only [pair,hb,hw,Selection.size,Selection.grid,chosen]
  cases which I (atBirth I p) with
  | none => simp
  | some e =>
    simp only [Option.map_some,Option.getD_some,e.isLt,decide_true,ite_true,
      Selection.load_spec,Selection.index_spec,binProfiles,Raw.tab_get]
    rfl

#print axioms pair_time
#print axioms pair_spec
end
end WTAP.Frontier.Profiles
