module

public import Uniform.Frontier.ProfileSpec
public import Uniform.Frontier.RealJointCore

@[expose] public section

/-!
Select precisely the portions born at the current vertex. Each local
column keeps the physical index used to insert its label in a global
purchase mask.
-/
namespace WTAP.Frontier.Sharing
open WTAP.Time Trimming Turing.MultiTapeTM ComputableInPolyTime

abbrev Item := Trimming.Row × ℕ
abbrev itemEnc := encProd rowEnc encUnary

def fresh (x : Context) (i : ℕ) : List Item :=
  x.2.2.zipIdx.filter fun a => decide (a.1.2.2.1.1 = i)

theorem fresh_time : ComputableInPolyTime (fun z : Context × ℕ => fresh z.1 z.2)
    (encProd contextEnc encUnary) (encList itemEnc) := by
  have x := fst contextEnc encUnary
  have l := (zipIdx rowEnc).comp x.snd'.snd'
  have r := (snd (encProd contextEnc encUnary) itemEnc).fst'.snd'.snd'.fst'.fst'
  exact filterWithInput (test := fun z a => decide (a.1.2.2.1.1 = z.2))
    l (r.decide_eq' (fst _ _).snd')

noncomputable section
variable (I : Input) (v : Raw.Vertices I)

abbrev Label := Joint.Fresh (Events.pieceArms I).birth v
def freshList : List (RealPiece I) :=
  (RealQuery.pieces I).filter fun p => decide ((Events.pieceArms I).birth p = v)

theorem mem_fresh (p : RealPiece I) :
    p ∈ freshList I v ↔ (Events.pieceArms I).birth p = v := by
  simp [freshList,(RealQuery.pieces_enum I).2]

abbrev Count := Fin (freshList I v).length

def freshOrder : Count I v ≃ Label I v := by
  let f : Count I v → Label I v := fun i =>
    ⟨(freshList I v).get i,(mem_fresh I v _).mp (List.get_mem _ _)⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    have hn : (freshList I v).Nodup := (RealQuery.pieces_enum I).1.filter _
    exact List.nodup_iff_injective_get.mp hn
      (congrArg Subtype.val h)
  · intro p
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((mem_fresh I v p.val).mpr p.property)
    exact ⟨i,Subtype.ext hi⟩

def piece (i : Count I v) := (freshOrder I v i).val
def item (p : RealPiece I) := (Events.row I p,Events.index I p)

theorem fresh_spec :
    fresh (context I.raw) v.val = List.ofFn fun i => item I (piece I v i) := by
  have eq (p : RealPiece I) :
      (Events.row I p).2.2.1.1 = ((Events.pieceArms I).birth p).val := by
    change (slot I (realLabel I p) (false,false)).1 = _
    rw [realSlot]
    rfl
  change _ = List.ofFn (item I ∘ (freshList I v).get)
  rw [← List.map_ofFn,List.ofFn_get,fresh,Events.indexed_spec,List.filter_map]
  simp only [Function.comp_def,eq,Fin.val_inj,freshList]
  rfl

#print axioms fresh_time
#print axioms fresh_spec
end
end WTAP.Frontier.Sharing
