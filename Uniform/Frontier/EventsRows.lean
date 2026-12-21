module

public import Uniform.Frontier.EventsCore
public import Uniform.Frontier.RealTrimMatchRaw
public import Uniform.Frontier.RealQueryOrder
public import Uniform.Frontier.RealExecute

@[expose] public section


/-!
Project the full arm bits and the birth slot of each real portion.
The incidence rows are edge-major and the bits within each row use
the same physical indices as the purchase labels.
-/
noncomputable section
namespace WTAP.Frontier.Events
open WTAP.Time ScheduleData Trimming Price

variable (I : Input)

abbrev pieceArms := Geometry.arms (Raw.realArms I) (Raw.trimData I).key
  (fun l => (I.r l : ℝ))

abbrev plan := Geometry.plan (Raw.realArms I) (Raw.trimData I).key
  (fun l => (I.r l : ℝ))

def row (p : RealPiece I) := Trimming.entry I (realLabel I p)
def index (p : RealPiece I) := ((realOrder I).symm p).val

theorem rows_spec :
    (context I.raw).2.2 = List.ofFn (fun j => row I (realOrder I j)) := by
  rw [context,realRows]
  rfl

theorem count_spec : (context I.raw).2.2.length = Fintype.card (RealPiece I) := by
  rw [rows_spec,List.length_ofFn]

theorem fullBit_spec (p : RealPiece I) (e : Fin I.e) :
    fullBit (row I p) e.val = true ↔ e ∈ Geometry.path (pieceArms I) p := by
  change ((slot I (realLabel I p) (false,false)).2.getD e.val false ||
    (slot I (realLabel I p) (false,true)).2.getD e.val false) = true ↔ _
  rw [realSlot,realSlot,Bool.or_eq_true,mask_mem,mask_mem]
  simp [Geometry.seg,Geometry.path,Geometry.fullArm,pieceArms,Geometry.arms,Bool.exists_bool]

theorem paths_spec :
    paths (context I.raw) =
      Codec.rows (realOrder I) (Geometry.path (pieceArms I)) (outLab I.e) := by
  let : DecidableEq (Fin I.e) := fun u v => Classical.propDecidable (u = v)
  have he : edges (context I.raw).1 = I.e := edges_eq I
  rw [paths,he,Codec.rows,Raw.ofFn_outLab (Codec.incidence (realOrder I)
    (Geometry.path (pieceArms I)))]
  apply Codec.tabulate
  intro e
  rw [rows_spec,List.map_ofFn,Codec.incidence]
  apply congrArg List.ofFn
  funext j
  apply Bool.eq_iff_iff.mpr
  exact (fullBit_spec I _ e).trans (@decide_eq_true_iff _ _).symm

theorem births_spec : births (context I.raw) =
    List.ofFn fun j => ((pieceArms I).birth (realOrder I j)).val := by
  rw [births,rows_spec,List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  change (slot I (realLabel I (realOrder I j)) (false,false)).1 = _
  rw [realSlot]
  rfl

theorem birth_spec (p : RealPiece I) :
    birth (context I.raw) (index I p) = ((pieceArms I).birth p).val := by
  rw [birth,births_spec,index,Raw.tab_get,Equiv.apply_symm_apply]

theorem indexed_spec : (context I.raw).2.2.zipIdx =
    (RealQuery.pieces I).map fun p => (row I p,index I p) := by
  rw [rows_spec,RealQuery.pieces,List.map_ofFn]
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp [index]

#print axioms paths_spec
#print axioms birth_spec
#print axioms indexed_spec
end WTAP.Frontier.Events
end
