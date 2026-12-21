module

public import Uniform.Frontier.Sharing
public import Uniform.Frontier.RepairRank
public import Uniform.Frontier.RealJointBuy

@[expose] public section

/-!
For each fresh portion, both rankings are injective on the incoming
support. For every edge on the corresponding arm the set of old
atoms missing it is an initial segment of the computed order.
-/
noncomputable section
namespace WTAP.Frontier.Sharing
open WTAP.Time Trimming Finset

variable (I : Input) (v : Raw.Vertices I) {D : Law (RealPiece I)} {t : Compress.Table}
  (u : Codec.View (realOrder I) D t)

def path := Geometry.path (Events.pieceArms I)
def arm (a : Count I v) (j : Bool) :=
  Geometry.fullArm (Events.pieceArms I) (piece I v a) j

def rank (j : Bool) (a : Count I v) (i : Fin D.support.card) :=
  Repair.rank u (path I) (arm I v a j) (u.order i).val

theorem injective (j : Bool) (a : Count I v) : Function.Injective (rank I v u j a) := by
  intro i i' he
  exact u.order.injective (Subtype.ext (Repair.rank_inj u _ _ he))

theorem initial (h : Uses D (Exec.allowed (Events.pieceArms I).birth v.val))
    (j : Bool) (a : Count I v) {e : Fin I.e} (he : e ∈ arm I v a j) :
    Orders.Initial (rank I v u j a)
      (JointBuy.missed (fun i => (u.order i).val) D (path I) e) := by
  have hn : Nested (path I) (Exec.allowed (Events.pieceArms I).birth v.val) (arm I v a j) :=
    Geometry.nested_old (Events.pieceArms I) v (freshOrder I v a) j
  have ha := ranked_initial h hn _ (Repair.rank_pos u _ _) (Repair.rank_mono u _ _) e he
  let : DecidableEq (RealPiece I) := fun x y => Classical.propDecidable (x = y)
  intro i hi k hk
  exact mem_filter.mpr ⟨mem_univ _,ha _ (mem_filter.mp hi).2 _ hk⟩

theorem arm_mask (a : Count I v) (j : Bool) :
    Profiles.maskOf (Events.row I (piece I v a)) j = mask (outLab I.e) (arm I v a j) := by
  let p := piece I v a
  have he : Profiles.maskOf (Events.row I p) j = (slot I (realLabel I p) (false,j)).2 := by
    cases j <;> rfl
  rw [he,realSlot]
  rfl

theorem priority_spec (j : Bool) (a : Count I v) :
    Repair.priority (Events.paths (context I.raw))
        (Profiles.maskOf (Events.row I (piece I v a)) j) t.1 =
      List.ofFn (rank I v u j a) := by
  rw [Events.paths_spec,arm_mask]
  have eq : t.1.map (Repair.hits (Codec.rows (realOrder I) (path I) (outLab I.e))
      (mask (outLab I.e) (arm I v a j))) = List.ofFn (Repair.ratings u (path I) (arm I v a j)) := by
    rw [u.keys,List.map_ofFn]
    exact congrArg List.ofFn (funext fun i =>
      Repair.hits_eq (path I) (arm I v a j) (outLab I.e) _ (u.order i).val)
  unfold Repair.priority
  unfold path at eq
  rw [eq,Raw.ranks_spec]
  exact congrArg List.ofFn (funext fun i => (Repair.rank_idx u (path I) (arm I v a j) i).symm)

#print axioms initial
#print axioms priority_spec
end WTAP.Frontier.Sharing
end
