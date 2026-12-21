module

public import Uniform.Frontier.RealArmsCore
public import Uniform.Frontier.Materialize

@[expose] public section


/-!
The actual preprocessing tables describe the initial real-valued arms
of the rooted input. Their union is the original cut path. Every edge
weight is exactly the indicator of the corresponding computed arm bit.
-/
noncomputable section
namespace WTAP.Frontier.Raw
open WTAP.Time WTAP.Price

variable (I : Input)

def realArms : Arms (tree I) (Fin I.l) :=
  Rooted.arms (tree I) (common_root I) (tips I)

theorem realPath : Undirected.path I.T I.ends = Geometry.path (realArms I) :=
  (rooted_paths I).trans (Rooted.path_eq (tree I) (common_root I) (tips I)).symm

theorem realCut : Cut (Geometry.path (realArms I)) (fun l => (I.r l : ℝ)) := by
  rw [← realPath]
  exact I.cut

theorem realFits : (trimData I).Fits (Geometry.path (realArms I)) (fun l => (I.r l : ℝ)) := by
  rw [← realPath]
  exact trim_fits I

theorem realBirth (l : Fin I.l) : (realArms I).birth l = birth I l := rfl

theorem realOrdered : Geometry.Ordered (realArms I) (trimData I).key :=
  key_ordered I

theorem realWeight (l : Fin I.l) (j : Bool) (e : Fin I.e) :
    (if (trimData I).onArm l j e then (1 : ℝ) else 0) = (realArms I).w l j e :=
  arm_spec I l j e

theorem realOnArm (l : Fin I.l) (j : Bool) (e : Fin I.e) :
    (trimData I).onArm l j e = true ↔ (realArms I).w l j e ≠ 0 := by
  rw [← realWeight]
  cases (trimData I).onArm l j e <;> simp

/-- All indices and masks are read from the same parsed input. -/
theorem realPrepared :
    let x := prepare I.raw
    let A := realArms I
    (∀ v : Fin I.n, x.1.1.getD v.val 0 = (perm I v).val) ∧
    (∀ e : Fin I.e, x.1.2.1.getD e.val (0,0) = (((tree I).src e).val,((tree I).dst e).val)) ∧
    (∀ l : Fin I.l, x.1.2.2.1.getD l.val (0,0) = ((A.tip l false).val,(A.tip l true).val)) ∧
    (∀ l : Fin I.l, Trimming.start x l.val = (A.birth l).val) ∧
    (∀ l : Fin I.l, Trimming.priority x l.val = (trimData I).key l) ∧
    (∀ l j e, Trimming.onArm x l.val j e.val = true ↔ A.w l j e ≠ 0) ∧
    Undirected.path I.T I.ends = Geometry.path A := by
  refine ⟨?_,?_,?_,Trimming.start_eq I,Trimming.priority_eq I,?_,realPath I⟩
  · intro v
    simp only [prepare_spec,labels,tab_get]
  · intro e
    simp only [prepare_spec,directed,tab_get]
  · intro l
    simp only [prepare_spec,endpoints,tab_get]
    rfl
  · intro l j e
    rw [Trimming.arm_eq]
    exact realOnArm I l j e

#print axioms realCut
#print axioms realOrdered
#print axioms realPrepared
end WTAP.Frontier.Raw
end
