module

public import Uniform.Frontier.RealJointGain

@[expose] public section

/-!
The union of each parent with the chosen local labels has the strong
sharing guarantee at this vertex. The local interface consists of exactly
the marginal upper bounds and the hit probability lower bounds.
-/
noncomputable section
namespace WTAP.Frontier.JointBuy
open WTAP.Time Trimming Finset

variable {I : Input} {v : Raw.Vertices I} {p d : ℕ}
    (f : Fin p ≃ Fresh I v) {old : Trace.State I}
    (order : Fin old.support.card ≃ ↥old.support)
    {x : Fin old.support.card → ℕ} {k l : Fin p → Fin old.support.card → ℕ}
    {Q : Fin p → Fin old.support.card → Fin 24 → ℕ}
    (hd : 0 < d) (hx : ∑ i, x i = d)
    (hv : ∀ a, Placement.Valid d x (k a) (l a) (profile f a) (Q a))

def LocalSpec (z : Fin p → Fin 24) (K : Local.Law (Finset (Fin p))) : Prop :=
  (∀ c, K.prob (fun S => c ∈ S) ≤ query f z c) ∧
  ∀ e, Local.response (Local.load (paths f) (query f z) e) ≤
    K.prob (fun S => Local.Hits (paths f) S e)

theorem shared (hgrid : ∀ i, Placement.mass d (x i) = old.p (order i).val)
    (hk : Prefix f order false k) (hl : Prefix f order true l)
    (hused : Uses old (Trace.allow I v.val))
    (K : (Marks.law24 hd hx hv).ι → Local.Law (Finset (Fin p)))
    (hs : ∀ i, LocalSpec f ((Marks.law24 hd hx hv).out i).2 (K i)) :
    Trace.Shared I Strong.g (Trace.strongGain I) v.val old
      (buy (fun i => (order i).val) (Marks.law24 hd hx hv) K (label f)) := by
  let D := Marks.law24 hd hx hv
  have ho : ∀ φ : Finset (RealPiece I) → ℝ,
      D.avg (fun t => φ (order t.1).val) = ∑ o, old.p o * φ o := by
    intro φ
    rw [Marks.law24_parent hd hx hv (fun i => φ (order i).val)]
    exact (sum_congr rfl fun i _ => congrArg (· * φ (order i).val) (hgrid i)).trans
      (order_sum order φ)
  have hm (c : Fin p) : D.avg (fun z => test f c z.2) ≤ Strong.g :=
    (Marks.law24_mean hd hx hv c).le.trans (Branch.average (profile f c))
  have hg := conditional_gain f order hd hx hv hgrid hk hl K (fun i => (hs i).2)
  obtain ⟨hu,hcost,hmiss,hgain⟩ :=
    buy_spec (fun i => (order i).val) D K hused (label f) (Trace.path I) (paths f)
      (fun _ => Subset.rfl) ho (size_nonneg f) (w := test f) hm (fun i => (hs i).1) hg
  refine ⟨?_,fun a => (hcost a).trans_eq (cost f Strong.g a),hmiss,hgain⟩
  rw [after f]
  exact hu

#print axioms shared
end WTAP.Frontier.JointBuy
