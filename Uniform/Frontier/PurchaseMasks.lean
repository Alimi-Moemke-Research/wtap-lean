module

public import Uniform.Frontier.PurchaseRun
public import Uniform.Frontier.RealOrders

@[expose] public section

/-!
The local solver numbers only the newly born pieces. The rows for
expansion are exactly the fibers of the label map into the full order.
-/
namespace WTAP.Frontier.Purchase
open WTAP.Time Trimming
open scoped Classical

variable (I : Input) (v : Raw.Vertices I)

theorem positions_eq :
    positions (context I.raw,v.val) =
      Codec.fibers (outLab _) (realOrder I) (Sharing.piece I v) := by
  simp only [positions, Events.count_spec, Sharing.fresh_spec, List.map_ofFn,
    Codec.fibers, Codec.rows]
  apply Codec.tabulate
  intro i
  rw [Codec.incidence]
  apply List.ext_getElem
  · simp
  intro j hj hk
  rw [List.getElem_ofFn,List.getElem_ofFn]
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, Sharing.item, Events.index, decide_eq_true_eq, Finset.mem_singleton]
  exact Fin.val_inj.trans (realOrder I).eq_symm_apply

theorem unite_eq {X : Type} [Fintype X] (lab : Fin (Fintype.card X) ≃ X)
    (a b : Finset X) :
    unite (mask lab a) (mask lab b) = mask lab (a ∪ b) := by
  unfold unite mask
  apply List.ext_getElem
  · simp
  intro j hj hk
  rw [List.getElem_map, List.getElem_zip, List.getElem_ofFn, List.getElem_ofFn, List.getElem_ofFn]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_union]

theorem expanded_eq {D : Law (RealPiece I)} {t : Compress.Table}
    (u : Codec.View (realOrder I) D t) (d : ℕ) {c : Marks.Tagged}
    {i : Fin D.support.card} (hi : c.1 = i.val) (s : Finset (Sharing.Count I v)) :
    expanded (context I.raw,v.val,d,t) c (mask (outLab _) s) =
      mask (realOrder I) (Orders.combine (Sharing.piece I v) ((u.order i).val,s)) := by
  simp only [expanded, hi, u.key, positions_eq, Codec.image_eq, unite_eq, Orders.combine]

#print axioms expanded_eq
end WTAP.Frontier.Purchase
