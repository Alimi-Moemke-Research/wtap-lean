module

public import CslibFrontier.Foundations.Data.List.Lookup
public import Uniform.Frontier.Repair
public import Uniform.Frontier.RealRepair

@[expose] public section

/-!
Each original atom contributes its leftover weight at its old mask and
the transferred weight at the mask with one extra bit. Collecting all
equal masks computes the exact probability prescribed by Transfer.buy.
-/
noncomputable section
namespace WTAP.Frontier.Repair
open WTAP.Time Compress Finset
open scoped Classical

variable {X : Type} [Fintype X] {lab : Fin (Fintype.card X) ≃ X}
    {D : Law X} {t : Table} (v : Codec.View lab D t)

theorem insert_eq (lab : Fin (Fintype.card X) ≃ X) (l : X) (s : Finset X) :
    insertBit (lab.symm l).val (mask lab s) = mask lab (insert l s) := by
  rw [insertBit,mask,List.set_ofFn,mask]
  apply congrArg List.ofFn
  funext i
  by_cases hi : i = lab.symm l
  · simp [hi]
  · have hh : lab i ≠ l := mt lab.eq_symm_apply.mpr hi
    simp [hi,hh]

theorem massAt_eq (f : Finset X → Finset X) {u : List ℚ} (len : u.length = D.support.card)
    (w : Finset X → ℝ) (hw : ∀ i, (u.getD i.val 0 : ℝ) = w (v.order i).val)
    (hz : ∀ s, D.p s = 0 → w s = 0) (s : Finset X) :
    (Codec.massAt (List.ofFn (fun j => mask lab (f (v.order j).val)),u) (mask lab s) : ℝ) =
      ∑ a, if f a = s then w a else 0 := by
  simp only [Codec.massAt,Masks.chance,len]
  rw [Codec.tabulate (g := fun j : Fin D.support.card =>
      if decide (mask lab (f (v.order j).val) = mask lab s) then u.getD j.val 0 else 0)
      (fun j => by rw [Raw.tab_get]),List.sum_ofFn,Rat.cast_sum]
  refine Eq.trans ?_ (Codec.sum_support D v.order (fun a => if f a = s then w a else 0)
    (fun a h => by simp [hz a h]))
  apply sum_congr rfl
  intro i _
  simp only [decide_eq_true_eq,(Codec.mask_inj lab).eq_iff]
  split
  · exact hw _
  · exact Rat.cast_zero

variable (T : Transfer D) {u : List ℚ} (len : u.length = D.support.card)
    (hw : ∀ i, (u.getD i.val 0 : ℝ) = T.w (v.order i).val)
include len hw

theorem balance_eq (l : X) (s : Finset X) :
    (balance (lab.symm l).val t u (mask lab s) : ℝ) = (T.buy l).p s := by
  have hz (a) (h : D.p a = 0) : T.w a = 0 :=
    le_antisymm ((T.cap a).trans_eq h) (T.nonneg a)
  have he (i : Fin D.support.card) :
      ((rest t.2 u).getD i.val 0 : ℝ) = D.p (v.order i).val - T.w (v.order i).val := by
    rw [rest,v.len,List.getD_eq_getElem _ _ (by simp),List.getElem_map,List.getElem_range,
      Rat.cast_sub,v.weight,hw]
  have hl : (rest t.2 u).length = D.support.card := by simp [rest,v.len]
  have left := massAt_eq v id hl (fun a => D.p a - T.w a) he
    (fun a h => by simp [h,hz a h]) s
  have right := massAt_eq v (insert l) len T.w hw hz s
  simp only [id_eq,sum_ite_eq',mem_univ,ite_true] at left
  rw [balance,Rat.cast_add,v.keys,List.map_ofFn]
  simp only [Function.comp_def,insert_eq]
  exact congrArg₂ (· + ·) left right

omit len hw in
theorem buy_support (l : X) (s : Finset X) (hs : s ∈ (T.buy l).support) :
    s ∈ D.support ∨ ∃ a ∈ D.support, insert l a = s := by
  by_contra hn
  apply (Codec.mem_support.mp hs).not_ge
  apply add_nonpos
  · exact sub_nonpos.mpr ((le_of_not_gt fun h => hn (.inl (Codec.mem_support.mpr h))).trans
      (T.nonneg s))
  · apply sum_nonpos
    intro a _
    split
    next he =>
      exact (T.cap a).trans (le_of_not_gt fun h => hn (.inr ⟨a,Codec.mem_support.mpr h,he⟩))
    · exact le_rfl

theorem buy_view (l : X) :
    Nonempty (Codec.View lab (T.buy l) (buy (lab.symm l).val t u)) := by
  let xs := List.ofFn fun i => (v.order i).val
  let cand := (xs ++ xs.map (insert l)).dedup
  let test := fun k => decide (0 < balance (lab.symm l).val t u k)
  let ss := cand.filter (test ∘ mask lab)
  have old (s : Finset X) : s ∈ xs ↔ s ∈ D.support := by
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨i,rfl⟩
      exact (v.order i).property
    · intro hs
      exact ⟨v.order.symm ⟨s,hs⟩,by simp⟩
  have mem (s : Finset X) : s ∈ ss ↔ s ∈ (T.buy l).support := by
    have ht : test (mask lab s) = true ↔ s ∈ (T.buy l).support := by
      rw [Codec.mem_support,← balance_eq v T len hw,Rat.cast_pos]
      exact decide_eq_true_iff
    simp only [ss,cand,List.mem_filter,Function.comp_apply,ht,List.mem_dedup,
      List.mem_append,List.mem_map,old]
    exact ⟨And.right,fun h => ⟨buy_support T l s h,h⟩⟩
  have ks : (buy (lab.symm l).val t u).1 = ss.map (mask lab) := by
    have he : t.1 ++ t.1.map (insertBit (lab.symm l).val) =
        (xs ++ xs.map (insert l)).map (mask lab) := by
      simp only [v.keys,xs,List.map_append,List.map_ofFn,Function.comp_def,insert_eq]
    change (t.1 ++ t.1.map (insertBit (lab.symm l).val)).dedup.filter test = _
    rw [he,List.dedup_map_of_injective (Codec.mask_inj lab),List.filter_map]
  let p (i : Fin ss.length) : ↥(T.buy l).support := ⟨ss.get i,(mem _).mp (List.get_mem ss i)⟩
  have nd : ss.Nodup := (List.nodup_dedup _).filter _
  have bij : Function.Bijective p := by
    refine ⟨fun i j h => List.nodup_iff_injective_get.mp nd (congrArg Subtype.val h),?_⟩
    intro s
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((mem _).mpr s.property)
    exact ⟨i,Subtype.ext hi⟩
  have ws : (buy (lab.symm l).val t u).2 = (ss.map (mask lab)).map
      (balance (lab.symm l).val t u) := congrArg (List.map _) ks
  refine Codec.View.of_order (Equiv.ofBijective p bij) ?_ ?_ ?_
  · change _ = List.ofFn fun i => mask lab (ss.get i)
    simp [ks]
  · simp [ws]
  · intro i
    rw [ws,List.getD_eq_getElem _ _ (by simp),List.getElem_map,List.getElem_map]
    exact balance_eq v T len hw l _

#print axioms buy_view
end WTAP.Frontier.Repair
end
