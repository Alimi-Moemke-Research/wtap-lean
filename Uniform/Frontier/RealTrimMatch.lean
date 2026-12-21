module

public import Uniform.Frontier.RealTable
public import Uniform.Frontier.RealTrimTable

@[expose] public section


/-!
The table specification from Time.TrimTable. Both the activation time
and the segment of each of the four choices survive reindexing along
the bijection between real portions and integer labels.
-/
namespace WTAP.Time.TrimData
open Finset Price Geometry
variable {L E : Type} [Fintype L] [Fintype E] {n : ℕ}

variable {D : Tree (Fin n) E} {A : Arms D L} {x : L → ℝ} {T : TrimData L E}
    (hw : ∀ l, (T.d:ℝ) * x l = T.weight l)
    (ha : ∀ l j e, T.onArm l j e = true ↔ A.w l j e ≠ 0)

include hw ha

omit [Fintype L] in
theorem fits : T.Fits (Geometry.path A) x := by
  classical
  refine ⟨hw,fun l e => ?_⟩
  simp [Geometry.path,ha,Bool.exists_bool]

theorem matched {p : Piece A T.key x} {q : T.Label}
    (hp : q.1 = p.1) (he : (T.d:ℝ)*p.2.val = q.2.val) (c : Choice) :
    T.segment q c = Geometry.seg A p c ∧
    T.stage D.src A.birth q c = Geometry.stage A p c := by
  classical
  have hs : T.segment q c = Geometry.seg A p c := by
    ext e
    rcases c with ⟨b,j⟩
    cases b <;> simp [segment,Geometry.seg,saved,fullArm,ha,(fits hw ha).seen hp he,hp]
  refine ⟨hs,?_⟩
  unfold stage Geometry.stage
  simp only [hp,hs]
  split
  · next hh => simp only [Geometry.seg,hh,ite_true,activation]
  · rfl

theorem table_correct_of_match (hc : Cut (Geometry.path A) x)
    (φ : Piece A T.key x ≃ T.Label)
    (hφ : ∀ p, (φ p).1 = p.1 ∧ (T.d:ℝ)*p.2.val = (φ p).2.val) :
    Schedule.Table.Correct A T.key x (T.reindex (T.table D.src A.birth) φ) := by
  have hf := fits hw ha
  refine ⟨?_,?_,?_⟩
  · exact fun p => hf.width hc (hφ p).1 (hφ p).2
  · exact funext fun p => funext fun c => (matched hw ha (hφ p).1 (hφ p).2 c).2
  · exact funext fun p => funext fun c => (matched hw ha (hφ p).1 (hφ p).2 c).1

theorem table_spec (hc : Cut (Geometry.path A) x) :
    ∃ φ : Piece A T.key x ≃ T.Label,
      (∀ p, (φ p).1 = p.1 ∧ (T.d:ℝ)*p.2.val = (φ p).2.val) ∧
      Schedule.Table.Correct A T.key x (T.reindex (T.table D.src A.birth) φ) := by
  obtain ⟨φ,hφ⟩ := (fits hw ha).matches hc
  exact ⟨φ,hφ,table_correct_of_match hw ha hc φ hφ⟩

#print axioms table_spec
end WTAP.Time.TrimData
