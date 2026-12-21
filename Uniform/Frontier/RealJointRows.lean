module

public import Uniform.Frontier.RealJointCore
public import Uniform.Frontier.Trace

@[expose] public section

/-!
Index the fresh pieces in their physical order. The retained mass is
exactly the birth counter, and on every retained edge one arm carries
a profile selected by that edge's computed branch row.
-/
noncomputable section
namespace WTAP.Frontier.JointBuy
open WTAP.Time Trimming Finset
open scoped Classical

abbrev added {L C : Type} [Fintype C] (allowed : Finset L) (m : C → L) :=
  allowed ∪ univ.image m

abbrev charge {L C : Type} [Fintype C] (m : C → L) (x : C → ℝ) (g : ℝ) (a : L) :=
  ∑ c ∈ univ.filter (fun c => m c = a), g * x c

abbrev Fresh (I : Input) (v : Raw.Vertices I) :=
  Joint.Fresh (Events.pieceArms I).birth v

variable {I : Input} {v : Raw.Vertices I} {p : ℕ} (f : Fin p ≃ Fresh I v)

abbrev label (c : Fin p) : RealPiece I := (f c).val
abbrev paths (c : Fin p) := Trace.path I (label f c)
abbrev size (c : Fin p) := Trim.size (label f c)
abbrev profile (c : Fin p) := Profiles.chosen I (label f c) false
abbrev arm (c : Fin p) (j : Bool) := Geometry.fullArm (Events.pieceArms I) (label f c) j
abbrev retained (e : Fin I.e) (c : Fin p) :=
  Joint.mass Trim.retained Trim.size (Events.pieceArms I).birth v e (f c)

theorem size_nonneg (c : Fin p) : 0 ≤ size f c := (Trim.size_pos _).le

theorem before (c : Fin p) (j : Bool) :
    Nested (Trace.path I) (Trace.allow I v.val) (arm f c j) :=
  Geometry.nested_old (Events.pieceArms I) v (f c) j

theorem after :
    Trace.allow I (v.val + 1) = added (Trace.allow I v.val) (label f) := by
  change Joint.allow _ _ = _
  rw [Joint.allow_succ]
  unfold added
  congr 1
  ext a
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨f.symm i,congrArg Subtype.val (f.apply_symm_apply i)⟩
  · rintro ⟨i,rfl⟩
    exact ⟨f i,rfl⟩

theorem cost (g : ℝ) (a : RealPiece I) :
    charge (label f) (size f) g a = Trace.joint I g v.val a := by
  have he := Joint.cost (Events.pieceArms I).birth Trim.size g v a
  unfold charge
  rw [sum_filter] at he ⊢
  rw [← f.sum_comp] at he
  exact he

theorem birth (e : Fin I.e) : ∑ c, retained f e c = (realCounts I e).a v.val :=
  (f.sum_comp (Joint.mass Trim.retained Trim.size (Events.pieceArms I).birth v e)).trans
    (Geometry.birth_sum (Raw.realArms I) (Raw.realCut I) (Raw.key_injective I) v e).symm

theorem retained_nonneg (e : Fin I.e) (c : Fin p) : 0 ≤ retained f e c :=
  Joint.mass_nonneg (fun _ => (Trim.size_pos _).le) e (f c)

theorem retained_le (e : Fin I.e) (c : Fin p) :
    retained f e c ≤ if e ∈ paths f c then size f c else 0 := by
  by_cases h : Trim.retained e (label f c)
  · have he : e ∈ paths f c := Trim.retained_on_path (label f c) h
    rw [ite_eq_left he]
    exact le_of_eq (ite_eq_left h)
  · have hz : retained f e c = 0 := ite_eq_right h
    rw [hz]
    split
    · exact size_nonneg f c
    · exact le_rfl

theorem chosen_arm (e : Fin I.e) (c : Fin p) (h : 0 < retained f e c) :
    (e ∈ arm f c false ∧ ∃ b, Branch.variant (Profiles.rows I e v.val) b = profile f c) ∨
    (e ∈ arm f c true ∧ ∃ b, Branch.variant (Profiles.rows I e v.val) b =
      Branch.opposite (profile f c)) := by
  have he : e ∈ paths f c := Trim.retained_on_path (label f c) (Joint.kept_of_mass h)
  obtain ⟨j,hj⟩ := (mem_filter.mp he).2
  obtain ⟨b,hb⟩ := Profiles.variant_spec I (label f c) j e hj
  have hb' : Profiles.atBirth I (label f c) = v := (f c).property
  rw [hb'] at hb
  cases j
  · exact Or.inl ⟨mem_filter.mpr ⟨mem_univ _,hj⟩,b,hb⟩
  · exact Or.inr ⟨mem_filter.mpr ⟨mem_univ _,hj⟩,b,hb.trans (Profiles.complementary I _).symm⟩

#print axioms after
#print axioms birth
#print axioms chosen_arm
end WTAP.Frontier.JointBuy
