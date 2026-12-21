module

public import Uniform.Frontier.RealJointRows
public import Uniform.Frontier.RealJointMass
public import Uniform.Frontier.MarksGain

@[expose] public section

/-!
For each fresh piece with positive retained mass, apply one of the
two priority guarantees to the actual marked distribution. Average
these bounds over the retained mass to obtain the edge deficit decrease.
-/
noncomputable section
namespace WTAP.Frontier.JointBuy
open WTAP.Time Trimming Finset

variable {I : Input} {v : Raw.Vertices I} {p d : ℕ}
    (f : Fin p ≃ Fresh I v) {old : Trace.State I}
    (order : Fin old.support.card ≃ ↥old.support)

abbrev test (c : Fin p) (z : Fin p → Fin 24) := Placement.value (profile f c) (z c)
abbrev query (z : Fin p → Fin 24) (c : Fin p) := size f c * test f c z

abbrev missSet (e : Fin I.e) :=
  missed (fun i => (order i).val) old (Trace.path I) e

def Prefix (j : Bool) (k : Fin p → Fin old.support.card → ℕ) :=
  ∀ c e, e ∈ arm f c j → Orders.Initial (k c) (missSet order e)

variable {x : Fin old.support.card → ℕ} {k l : Fin p → Fin old.support.card → ℕ}
    {Q : Fin p → Fin old.support.card → Fin 24 → ℕ}
    (hd : 0 < d) (hx : ∑ i, x i = d)
    (hv : ∀ a, Placement.Valid d x (k a) (l a) (profile f a) (Q a))
    (hgrid : ∀ i, Placement.mass d (x i) = old.p (order i).val)
    (hk : Prefix f order false k) (hl : Prefix f order true l)

include hgrid hk hl

theorem mark_gain (e : Fin I.e) (c : Fin p) (hc : 0 < retained f e c) :
    Trace.gain I (Trace.strongGain I) e v.val (old.miss (Trace.path I) e) ≤
      (Marks.law24 hd hx hv).avg (fun z => if z.1 ∈ missSet order e then
        Local.response ((realCounts I e).a v.val * test f c z.2) else 0) := by
  have he : (∑ i ∈ missSet order e, Placement.mass d (x i)) = old.miss (Trace.path I) e :=
    (sum_congr rfl fun i _ => hgrid i).trans (missed_sum order (Trace.path I) e)
  have ha := (realCounts I e).an v.val v.isLt
  have bound (t : Branch.Row) (b : Bool) (hb : Branch.variant (Profiles.rows I e v.val) b = t) :
      Trace.gain I (Trace.strongGain I) e v.val (old.miss (Trace.path I) e) ≤
        Cert.gain (Branch.w t) ((realCounts I e).a v.val)
          (∑ i ∈ missSet order e, Placement.mass d (x i)) := by
    rw [he]
    exact (le_max_left _ _).trans (Joint.min_gain (Cert.IntCheck.side (Profiles.rows I e v.val))
      t ⟨b,congrArg Branch.w hb⟩ ha _)
  rcases chosen_arm f e c hc with ⟨hm,b,hb⟩ | ⟨hm,b,hb⟩
  · exact (bound _ b hb).trans (Marks.law24_gain hd hx hv c _ ha _
      (.inl ⟨hk c e hm,rfl⟩))
  · exact (bound _ b hb).trans (Marks.law24_gain hd hx hv c _ ha _
      (.inr ⟨hl c e hm,rfl⟩))

theorem conditional_gain (K : (Marks.law24 hd hx hv).ι → Local.Law (Finset (Fin p)))
    (hhit : ∀ i e, Local.response (Local.load (paths f) (query f ((Marks.law24 hd hx hv).out i).2) e)
      ≤ (K i).prob (fun S => Local.Hits (paths f) S e)) (e : Fin I.e) :
    let D := Marks.law24 hd hx hv
    Trace.gain I (Trace.strongGain I) e v.val (old.miss (Trace.path I) e) ≤
      ∑ i, D.mass i * (if (D.out i).1 ∈ missSet order e then
        (K i).prob (fun S => Local.Hits (paths f) S e) else 0) := by
  intro D
  refine weighted_marked (D := D) K (missSet order e) (fun S => Local.Hits (paths f) S e)
    (B := retained f e) (G := Trace.gain I (Trace.strongGain I) e v.val (old.miss (Trace.path I) e))
    (retained_nonneg f e) ?_
    (fun c z => Local.response ((∑ t, retained f e t) * test f c z)) ?_ ?_
  · intro h
    simp [Trace.gain,Trace.strongGain,← birth f e,h,Strong.Side.G,Cert.gain_zero]
  · intro c hc
    rw [birth]
    exact mark_gain f order hd hx hv hgrid hk hl e c hc
  · intro i
    exact Orders.weighted_hit (paths f) e (b := retained f e) (x := size f)
      (v := fun c => test f c ((Marks.law24 hd hx hv).out i).2)
      (retained_nonneg f e) (retained_le f e) (fun c => (Branch.height (profile f c) _ ((D.out i).2 c).isLt).1)
      (hhit i e)

#print axioms mark_gain
#print axioms conditional_gain
end WTAP.Frontier.JointBuy
