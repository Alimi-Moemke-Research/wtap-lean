module

public import Uniform.Frontier.PurchaseEval
public import Uniform.Frontier.PurchaseMasks
public import Uniform.Frontier.RealJointShare

@[expose] public section

/-!
The multiplicities of equal marks and equal outcomes are significant.
Use the physical cell order exactly once in the outer sum, then take
the pushforward along union with the old outcome.
-/
noncomputable section
namespace WTAP.Frontier.Purchase
open WTAP.Time Trimming Finset

variable (I : Input) (v : Raw.Vertices I) {D : Law (RealPiece I)} {t : Compress.Table}
    (u : Codec.View (realOrder I) D t) (d : ℕ)

theorem batch_view {s : Solver}
    (A : Local.Law (Fin D.support.card × Offer.MarksAt I v))
    (tag : A.ι → Marks.Tagged) (e : Fin (Fintype.card A.ι) ≃ A.ι)
    (ht : Sharing.tickets (context I.raw,v.val,d,t) = List.ofFn fun i => tag (e i))
    (hi : ∀ i, (tag i).1 = (A.out i).1.val)
    (hm : ∀ i, Placement.mass d (tag i).2.1 = A.mass i)
    (K : A.ι → Local.Law (Finset (Sharing.Count I v)))
    (hk : ∀ i, ∀ φ : Tape → ℝ,
      let z : Sharing.Job := (context I.raw,v.val,d,t)
      evalRows (block z (tag i) (answer s z (tag i))) φ =
        Placement.mass d (tag i).2.1 * (K i).avg
          (fun S => φ (expanded z (tag i) (mask (outLab _) S)))) :
    Nonempty (Codec.View (realOrder I)
      (JointBuy.buy (fun i => (u.order i).val) A K (Sharing.piece I v))
      (run s (context I.raw,v.val,d,t))) := by
  apply collect_view
  intro φ
  rw [eval_batch,ht,List.map_ofFn,List.sum_ofFn,JointBuy.buy,Orders.update_expect,
    JointBuy.pairs_avg,← Equiv.sum_comp e]
  apply sum_congr rfl
  intro j _
  simp only [Function.comp_apply,hk,hm,expanded_eq I v u d (hi _)]

#print axioms batch_view
end WTAP.Frontier.Purchase
end
