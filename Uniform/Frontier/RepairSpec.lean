module

public import Uniform.Frontier.RepairBuy
public import Uniform.Frontier.RepairRank
public import Uniform.Frontier.RealRepairTransferCard

@[expose] public section

/-!
The executable prefix transfer satisfies the single-repair guarantees.
The support grows by at most one row, since only the atom containing
the prefix boundary can have two positive contributions.
-/
noncomputable section
namespace WTAP.Frontier.Repair
open WTAP.Time Compress Finset
open scoped Classical

variable {X E : Type} [Fintype X] [Fintype E]
    {lab : Fin (Fintype.card X) ≃ X} {D : Law X} {t : Table}
    (v : Codec.View lab D t) (path : X → Finset E) (seg : Finset E)
    (edges : Fin (Fintype.card E) ≃ E)

theorem before_eq (i : Fin D.support.card) :
    (before (priority (Codec.rows lab path edges) (mask edges seg) t.1) t.2 i.val : ℝ) =
      ∑ a ∈ univ.filter (fun a => rank v path seg a < rank v path seg (v.order i).val), D.p a := by
  let f := fun a => rank v path seg a < rank v path seg (v.order i).val
  rw [before,v.len,Codec.tabulate (g := fun j : Fin D.support.card =>
    if decide (f (v.order j).val) then t.2.getD j.val 0 else 0)
    (fun j => by rw [priority_eq v,priority_eq v]),List.sum_ofFn,Rat.cast_sum,sum_filter]
  refine Eq.trans ?_ (Codec.sum_support D v.order (fun s => if f s then D.p s else 0)
    (fun s h => by simp [h]))
  apply sum_congr rfl
  intro j _
  simp only [decide_eq_true_eq]
  split
  · exact v.weight j
  · exact Rat.cast_zero

theorem moves_eq (l : X) (b : ℚ) (i : Fin D.support.card) :
    ((moves (Codec.rows lab path edges) ((lab.symm l).val,mask edges seg,b) t).getD
      i.val 0 : ℝ) = (Transfer.prefix D (rank v path seg) b).w (v.order i).val := by
  rw [moves,v.len,List.getD_eq_getElem _ _ (by simp),List.getElem_map,List.getElem_range]
  simp only [portion,Rat.cast_min,Rat.cast_max,Rat.cast_sub,Rat.cast_zero,v.weight,
    before_eq v,Transfer.prefix,Orders.front]

theorem step_view (l : X) (b : ℚ) :
    Nonempty (Codec.View lab ((Transfer.prefix D (rank v path seg) b).buy l)
      (step (Codec.rows lab path edges) ((lab.symm l).val,mask edges seg,b) t)) :=
  buy_view v _ (by simp [moves,v.len]) (moves_eq v path seg edges l b) l

theorem step_spec {path : X → Finset E} {seg : Finset E} {allowed : Finset X}
    (v : Codec.View lab D t) (hd : Uses D allowed) (h : Nested path allowed seg)
    (l : X) (hl : l ∈ allowed) (hseg : seg ⊆ path l) (b : ℚ) (hb : 0 ≤ b) :
    let u := step (Codec.rows lab path edges) ((lab.symm l).val,mask edges seg,b) t
    u.1.length ≤ t.1.length + 1 ∧
    ∃ Q : Law X, Nonempty (Codec.View lab Q u) ∧ Uses Q allowed ∧
      (∀ j, Q.marg j ≤ D.marg j + if j = l then (b : ℝ) else 0) ∧
      (∀ e, Q.miss path e ≤ D.miss path e) ∧
      ∀ e ∈ seg, Q.miss path e = max (D.miss path e - b) 0 := by
  obtain ⟨vu⟩ := step_view v path seg edges l b
  refine ⟨?_,_,⟨vu⟩,ranked_repair hd h l hl hseg (b : ℝ) (Rat.cast_nonneg.mpr hb)
    (rank v path seg) (rank_inj v path seg) (rank_pos v path seg) (rank_mono v path seg)⟩
  rw [vu.card,v.card]
  exact Transfer.buy_card _ _ (rank_inj v path seg) _ _

#print axioms step_view
#print axioms step_spec
end WTAP.Frontier.Repair
end
