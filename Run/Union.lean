module

public import Run.Gain

@[expose] public section

/-! Conditional rounding, union with each old parent, and the shared-step
invariant.  A clipped fractional load bounds the conditional hit probability.
Multiplying by the parent mass recovers the joint LP inequality. -/
noncomputable section
namespace WTAP.Frontier.Coupling
open WTAP.Time Trimming Finset RowCalc Orders
open scoped Classical

variable {I : Input} {D : Law (RealPiece I)} {t : Compress.Table}
    (v : Raw.Vertices I) (u : Codec.View (realOrder I) D t)

private theorem clipped {p : ℕ} (a : Fin p → Finset (Fin I.e)) (w : ℝ)
    (hw : 0 < w) (x : Fin p → ℝ) (e : Fin I.e) :
    w - max (w - Local.load a x e) 0 =
      w * min (Local.load a (fun l => x l / w) e) 1 := by
  have hl : Local.load a (fun l => x l / w) e = Local.load a x e / w := by
    simp [Local.load,sum_div,ite_div]
  rw [hl,mul_min_of_nonneg _ _ hw.le,mul_one,mul_div_cancel₀ _ hw.ne']
  rcases le_total (Local.load a x e) w with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),min_eq_left h,sub_sub_cancel]
  · rw [max_eq_right (sub_nonpos.mpr h),min_eq_right h,sub_zero]

set_option maxHeartbeats 1300000 in
theorem shared {Φ : Trace.Gain I} {y : Fin D.support.card → Sharing.Count I v → ℝ}
    (hu : Uses D (Trace.allow I v.val))
    (h : JointLP.Good (Offer.path I v) (misses u) (mass u) (budget v) (target v D Φ) y)
    (K : Fin D.support.card → Local.Law (Finset (Sharing.Count I v)))
    (hk : ∀ i l, (K i).prob (fun S => l ∈ S) ≤ y i l / mass u i)
    (hit : ∀ i e, min (Local.load (Offer.path I v) (fun l => y i l / mass u i) e) 1 ≤
      (K i).prob (fun S => Local.Hits (Offer.path I v) S e)) :
    Trace.Shared I g Φ v.val D
      (JointBuy.buy (fun i => (u.order i).val) (ExactBatch.parents u) K (Sharing.piece I v)) := by
  let R := JointBuy.pairs (fun i => (u.order i).val) (ExactBatch.parents u) K
  let label := Sharing.piece I v
  have hold : Preserves R D := by
    intro φ
    unfold R
    rw [JointBuy.pairs_avg (fun i => (u.order i).val) (ExactBatch.parents u) K]
    simp only [Local.Law.avg_const]
    exact JointBuy.order_sum u.order φ
  have hpay (l : Sharing.Count I v) : R.prob (fun x => l ∈ x.2) ≤ budget v l := by
    unfold R
    rw [Local.Law.prob,JointBuy.pairs_avg (fun i => (u.order i).val) (ExactBatch.parents u) K]
    refine le_trans (sum_le_sum fun i _ => ?_) (h.2.1 l)
    exact (le_div_iff₀' (mass_pos u i)).mp (hk i l)
  have hmiss (e : Fin I.e) := update_miss hold label (Trace.path I)
    (paths := Offer.path I v) (fun _ => Subset.rfl) e
  have hm := update_marg hold label (x := JointBuy.size (Sharing.freshOrder I v)) (g := g) hpay
  refine ⟨?_,fun l => (hm l).trans_eq (JointBuy.cost (Sharing.freshOrder I v) g l),?_,?_⟩
  · rw [JointBuy.after (Sharing.freshOrder I v)]
    exact enlarged_support hu label (update_possible hold label)
  · intro e
    exact (le_add_of_nonneg_right (R.prob_nonneg _)).trans (hmiss e)
  · intro e
    apply le_sub_iff_add_le.mpr
    apply le_trans _ (hmiss e)
    apply add_le_add le_rfl
    have H := h.2.2 e
    rw [target,le_sub_comm] at H
    nth_rw 2 [← missed_total u e] at H
    rw [← sum_sub_distrib] at H
    unfold R
    rw [Local.Law.prob,JointBuy.pairs_avg (fun i => (u.order i).val) (ExactBatch.parents u) K]
    refine H.trans (sum_le_sum fun i _ => ?_)
    change _ ≤ mass u i * (K i).avg (fun S =>
      Local.bit ((u.order i).val ∈ missing D (Trace.path I) e ∧ Local.Hits (Offer.path I v) S e))
    by_cases hi : e ∈ misses u i
    · rw [ite_eq_left hi,ite_eq_left hi,clipped _ _ (mass_pos u i)]
      simp only [(missing_eq u i e).mp hi,true_and]
      exact mul_le_mul_of_nonneg_left (hit i e) (mass_pos u i).le
    · simp [hi,mt (missing_eq u i e).mpr hi,Local.bit]

#print axioms feasible
#print axioms shared
end WTAP.Frontier.Coupling
end
