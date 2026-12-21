module

public import Uniform.Frontier.RepairBatchSpec
public import Uniform.Frontier.RealExecute

@[expose] public section

/-!
Run every scheduled option at a vertex. The resulting bit-level law
satisfies the geometric repair step with exactly the original option
costs and the delivery computed by the price matrix.
-/
noncomputable section
namespace WTAP.Frontier.Repair
open WTAP.Time Compress Finset Price Exec
open scoped Classical

variable {X E : Type} [Fintype X] [Fintype E] {n : ℕ}
    {tree : Tree (Fin n) E} {A : Arms tree X} {path : X → Finset E}
    (lab : Fin (Fintype.card X) ≃ X) (edges : Fin (Fintype.card E) ≃ E)
    (O : Options A path) (w : X → Choice → ℚ)

def event : X × Choice → Event :=
  encode lab edges Prod.fst (fun a => O.seg a.1 a.2) (fun a => w a.1 a.2)

theorem visit_spec {D : Law X} {t : Table} (v : Codec.View lab D t)
    (i : ℕ) (hi : i < n) (hd : Uses D (allowed A.birth (i+1)))
    (hw : ∀ l c, 0 ≤ w l c) (ys : List (X × Choice)) (nd : ys.Nodup)
    (he : ys.toFinset = O.events i) :
    let u := batch (Codec.rows lab path edges) (ys.map (event lab edges O w)) t
    let W := fun l c => (w l c : ℝ)
    u.1.length ≤ t.1.length + ys.length ∧
    ∃ Q : Law X, Nonempty (Codec.View lab Q u) ∧ Uses Q (allowed A.birth (i+1)) ∧
      (∀ j, Q.marg j ≤ D.marg j + O.cost W i j) ∧
      (∀ e, Q.miss path e ≤ D.miss path e) ∧
      ∀ e, Q.miss path e ≤ max (D.miss path e - pad (Price.load A.M W e) i) 0 := by
  intro u W
  have ht (p : X × Choice) (hp : p ∈ ys) : (O.atTime p.1 p.2).val = i :=
    (mem_filter.mp (show p ∈ O.events i by rw [← he]; exact List.mem_toFinset.mpr hp)).2
  obtain ⟨len,Q,vq,hq,hm,ho,hq'⟩ :=
    batch_spec edges Prod.fst (fun p : X × Choice => O.seg p.1 p.2)
      (fun p => w p.1 p.2) v hd ys nd
      (fun p hp => by rw [← ht p hp]; exact O.chain p.1 p.2)
      (fun p hp => mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_iff.mpr
        ((Fin.le_def.mp (O.timing p.1 p.2)).trans_eq (ht p hp))⟩)
      (fun p _ => O.sub p.1 p.2) (fun p _ => hw p.1 p.2)
  have he' (d : DecidableEq (X × Choice)) : @List.toFinset _ d ys = O.events i := by
    rw [← he]
    ext p
    simp
  simp only [he'] at hm hq'
  refine ⟨len,Q,vq,hq,fun j => ?_,ho,fun e => ?_⟩
  · rw [← O.charge_eq W i j]
    exact hm j
  · rw [← O.delivery_eq W ⟨i,hi⟩ e]
    exact hq' e

#print axioms visit_spec
end WTAP.Frontier.Repair
end
