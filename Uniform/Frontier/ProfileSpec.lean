module

public import Uniform.Frontier.Profiles

@[expose] public section

/-!
The pairs computed from the winning outgoing edges are the complementary
profiles needed for sharing. No arbitrary choice of a first arm edge
is passed to the implementation.
-/
noncomputable section
namespace WTAP.Frontier.Profiles
open WTAP.Time Schedule.Choice Trimming Price Branch

variable (I : Input) (p : RealPiece I)

def rows := (table I).rows (Raw.tree I) (List.finRange I.e)

theorem rows_valid : Rows (Raw.tree I) (realCounts I) (rows I) :=
  Selection.strong_allowed I

theorem complementary : opposite (chosen I p false) = chosen I p true := by
  simp only [chosen]
  cases h : which I (atBirth I p) with
  | none => rfl
  | some e =>
    have ns := (A I).separate p e (source I h)
    rcases ns with ha|hc
    · have h₀ : marked I p false e = false := Bool.eq_false_iff.mpr
        (fun hh => (marked_iff I p false e).mp hh ha)
      simp only [Bool.not_false,Bool.not_true,h₀]
      cases marked I p true e <;> rfl
    · have h₁ : marked I p true e = false := Bool.eq_false_iff.mpr
        (fun hh => (marked_iff I p true e).mp hh hc)
      simp only [Bool.not_false,Bool.not_true,h₁]
      cases marked I p false e <;> rfl

theorem row_at {v : Raw.Vertices I} {e : Fin I.e} (hs : (Raw.tree I).src e = v) :
    rows I e v.val =
    match which I v with
    | none => .base
    | some i => if e = i then .heavy (binAt I v i) else .light (binAt I v i) := by
  let r := ((table I).fork (Raw.tree I) (List.finRange I.e) v).1
  have ht : rows I e v.val = (follow (Raw.tree I) (List.finRange I.e) v r I.N e).1 := by
    have hv : v.val < I.N := v.isLt
    simp [rows,Schedule.Table.rows,Schedule.Table.route,r,hv]
    rfl
  have hr : rows I e v.val = r e := ht.trans
    ((propagation (Raw.tree I) (List.finRange I.e) v r (by simp)).1 e hs)
  rw [hr]
  change (pick (List.finRange I.e) (table I).D (Selection.old I v)).1 e = _
  simp only [which,pick]
  cases (scan (fun j => decide ((table I).D < 2 * Selection.old I v j)) (List.finRange I.e)).1 <;> rfl

theorem variant_spec (j : Bool) (e : Fin I.e) (he : (A I).w p j e ≠ 0) :
    ∃ b, variant (rows I e (atBirth I p).val) b = chosen I p j := by
  obtain ⟨f,hf,hf'⟩ := arm_first (A I) p j he
  have eq {i : Fin I.e} (hi : (A I).w p j i ≠ 0) :
      rows I e (atBirth I p).val = rows I i (atBirth I p).val :=
    arm_constant (A I) (rows_valid I) p j he hi
  unfold chosen
  cases h : which I (atBirth I p) with
  | none =>
    rw [eq hf',row_at I hf,h]
    exact ⟨false,rfl⟩
  | some i =>
    by_cases hm : marked I p j i = true
    · rw [eq ((marked_iff I p j i).mp hm),row_at I (source I h),h]
      simp only [ite_true,side,hm]
      exact ⟨false,rfl⟩
    · have hne : f ≠ i := fun hi => hm (hi ▸ (marked_iff I p j f).mpr hf')
      rw [eq hf',row_at I hf,h]
      simp only [hne,hm,side,ite_false]
      cases marked I p (!j) i
      · exact ⟨true,rfl⟩
      · exact ⟨false,rfl⟩

#print axioms complementary
#print axioms variant_spec
end WTAP.Frontier.Profiles
end
