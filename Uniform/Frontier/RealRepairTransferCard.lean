module

public import Uniform.Frontier.RealRepairTransfer
public import Uniform.Frontier.RealOrdersCore

@[expose] public section

/-!
A prefix transfer splits at most one atom. Coincident purchase masks
can only decrease the number of positive outcomes.
-/
noncomputable section
namespace WTAP.Transfer
open Finset
open scoped Classical
variable {L : Type} [Fintype L]

theorem buy_card (D : Law L) (r : Finset L → ℕ) (hr : Function.Injective r)
    (b : ℝ) (l : L) : ((Transfer.prefix D r b).buy l).support.card ≤ D.support.card + 1 := by
  let T := Transfer.prefix D r b
  let left := univ.filter (fun s => T.w s < D.p s)
  let right := univ.filter (fun s => 0 < T.w s)
  have joined : left ∪ right ⊆ D.support := by
    intro s hs
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hs with h|h
    · exact lt_of_le_of_lt (T.nonneg s) (mem_filter.mp h).2
    · exact lt_of_lt_of_le (mem_filter.mp h).2 (T.cap s)
  have split : (left ∩ right).card ≤ 1 := by
    apply card_le_one.mpr
    intro s hs t ht
    obtain ⟨hs₁,hs₂⟩ := mem_inter.mp hs
    obtain ⟨ht₁,ht₂⟩ := mem_inter.mp ht
    rcases lt_trichotomy (r s) (r t) with h|h|h
    · exact ((mem_filter.mp hs₁).2.ne (Orders.front_full D.nonneg h
        (mem_filter.mp ht₂).2)).elim
    · exact hr h
    · exact ((mem_filter.mp ht₁).2.ne (Orders.front_full D.nonneg h
        (mem_filter.mp hs₂).2)).elim
  have sub : (T.buy l).support ⊆ left ∪ right.image (insert l) := by
    intro t ht
    have hp := (mem_filter.mp ht).2
    by_cases h : T.w t < D.p t
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    apply mem_union_right
    by_contra hn
    have hz : (∑ s, if insert l s = t then T.w s else 0) = 0 := by
      apply sum_eq_zero
      intro s _
      split
      · next he =>
        exact le_antisymm (le_of_not_gt (fun hs => hn (mem_image.mpr
          ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩,he⟩))) (T.nonneg _)
      · rfl
    change 0 < D.p t - T.w t + _ at hp
    rw [hz,add_zero] at hp
    exact h (sub_pos.mp hp)
  calc
    _ ≤ (left ∪ right.image (insert l)).card := card_le_card sub
    _ ≤ left.card + (right.image (insert l)).card := card_union_le _ _
    _ ≤ left.card + right.card := Nat.add_le_add_left card_image_le _
    _ = (left ∪ right).card + (left ∩ right).card := (card_union_add_card_inter _ _).symm
    _ ≤ _ := Nat.add_le_add (card_le_card joined) split

#print axioms buy_card
end WTAP.Transfer
end
