module

public import Uniform.Frontier.RealOrdersCore

@[expose] public section

/-!
One assignment uses two protected prefixes and cuts a third prefix
from the free mass. At most three atoms are split by these operations.
-/
noncomputable section
namespace WTAP.Orders
open Finset
open scoped Classical
variable {Ω : Type} [Fintype Ω]

def entries (x : Ω → ℝ) : ℕ := (univ.filter (fun o => 0 < x o)).card

private def cuts (x u : Ω → ℝ) :=
  univ.filter (fun o => 0 < u o ∧ u o < x o)

private theorem cuts_one {k : Ω → ℕ} (hk : Function.Injective k)
    {x : Ω → ℝ} (hx : ∀ o, 0 ≤ x o) (a : ℝ) :
    (cuts x (front k x a)).card ≤ 1 := by
  apply card_le_one.mpr
  intro o ho i hi
  obtain ⟨ho,ho'⟩ := (mem_filter.mp ho).2
  obtain ⟨hi,hi'⟩ := (mem_filter.mp hi).2
  rcases lt_trichotomy (k o) (k i) with h|h|h
  · exact (ho'.ne (front_full hx h hi)).elim
  · exact hk h
  · exact (hi'.ne (front_full hx h ho)).elim

private theorem pieces_of_cuts {x u : Ω → ℝ} (hu : ∀ o, 0 ≤ u o)
    (hle : ∀ o, u o ≤ x o) :
    entries u + entries (fun o => x o - u o) ≤ entries x + (cuts x u).card := by
  let A := univ.filter (fun o => 0 < u o)
  let B := univ.filter (fun o => 0 < x o - u o)
  have hc : A ∪ B ⊆ univ.filter (fun o => 0 < x o) := by
    intro o ho
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp ho with ho|ho
    · exact (mem_filter.mp ho).2.trans_le (hle o)
    · exact (hu o).trans_lt (sub_pos.mp (mem_filter.mp ho).2)
  have hd : A ∩ B ⊆ cuts x u := by
    intro o ho
    obtain ⟨h,h'⟩ := mem_inter.mp ho
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2,sub_pos.mp (mem_filter.mp h').2⟩
  exact (card_union_add_card_inter A B).symm.le.trans
    (Nat.add_le_add (card_le_card hc) (card_le_card hd))

/-- The two protected prefixes and the final cut meet at most three
old entries in their interiors. -/
theorem placement_length {k₁ k₂ : Ω → ℕ}
    (hk₁ : Function.Injective k₁) (hk₂ : Function.Injective k₂)
    {x : Ω → ℝ} (hx : ∀ o, 0 ≤ x o) (b c h : ℝ) :
    let a := fun j => max 0 (x j - front k₁ x b j - front k₂ x c j)
    let u := front k₁ a h
    entries u + entries (fun j => x j - u j) ≤ entries x + 3 := by
  intro a u
  have ha : ∀ j, 0 ≤ a j := fun _ => le_max_left _ _
  have hle : ∀ j, u j ≤ x j := by
    intro j
    apply (front_le k₁ a h j).trans
    apply max_le (hx j)
    exact (sub_le_self _ (front_nonneg hx j)).trans (sub_le_self _ (front_nonneg hx j))
  have hs : cuts x u ⊆ cuts x (front k₁ x b) ∪ cuts x (front k₂ x c) ∪ cuts a u := by
    intro j hj
    obtain ⟨hj,hj'⟩ := (mem_filter.mp hj).2
    have hu : u j ≤ a j := front_le k₁ a h j
    have hh := (lt_max_iff.mp (show 0 < max 0
      (x j - front k₁ x b j - front k₂ x c j) from hj.trans_le hu)).resolve_left (lt_irrefl _)
    have h₁ : 0 ≤ front k₁ x b j := front_nonneg hx j
    have h₂ : 0 ≤ front k₂ x c j := front_nonneg hx j
    rcases h₁.eq_or_lt with he|hp
    · rcases h₂.eq_or_lt with he'|hp
      · have heq : a j = x j := by simp [a, ← he, ← he',max_eq_right (hx j)]
        exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,hj,heq.symm ▸ hj'⟩))
      · exact mem_union.mpr (.inl (mem_union.mpr (.inr
          (mem_filter.mpr ⟨mem_univ _,hp,by linarith only [hh,h₁]⟩))))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl
        (mem_filter.mpr ⟨mem_univ _,hp,by linarith only [hh,h₂]⟩))))
  apply (pieces_of_cuts (front_nonneg ha) hle).trans
  apply Nat.add_le_add_left
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (cuts_one hk₁ hx b) (cuts_one hk₂ hx c))) (cuts_one hk₁ ha h)))

def taken (k₁ k₂ : Ω → ℕ) (x : Ω → ℝ) (b c h : ℝ) :=
  front k₁ (fun j => max 0 (x j - front k₁ x b j - front k₂ x c j)) h

theorem taken_spec {k₁ k₂ : Ω → ℕ}
    (hk₁ : Function.Injective k₁) (hk₂ : Function.Injective k₂)
    {x : Ω → ℝ} (hx : ∀ j, 0 ≤ x j)
    {b c h : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : 0 ≤ h)
    (htotal : b + c + h = ∑ j, x j) :
    let u := taken k₁ k₂ x b c h
    (∀ j, 0 ≤ u j) ∧ (∑ j, u j) = h ∧
      (∀ j, front k₁ x b j ≤ x j - u j) ∧ (∀ j, front k₂ x c j ≤ x j - u j) ∧
      entries u + entries (fun j => x j - u j) ≤ entries x + 3 := by
  let a := fun j => max 0 (x j - front k₁ x b j - front k₂ x c j)
  have ha : ∀ j, 0 ≤ a j := fun _ => le_max_left _ _
  have hs : h ≤ ∑ j, a j := by
    have hsum : (∑ j, (x j - front k₁ x b j - front k₂ x c j)) ≤ ∑ j, a j :=
      sum_le_sum (fun _ _ => le_max_right _ _)
    rw [sum_sub_distrib, sum_sub_distrib, total_front hk₁ hx hb (by linarith),
      total_front hk₂ hx hc (by linarith)] at hsum
    linarith
  refine ⟨front_nonneg ha, total_front hk₁ ha hh hs, ?_, ?_,
    placement_length hk₁ hk₂ hx b c h⟩
  · intro j
    apply le_sub_comm.mp
    refine (front_le k₁ a h j).trans (max_le (sub_nonneg.mpr (front_le _ _ _ _)) ?_)
    exact sub_le_self _ (front_nonneg hx j)
  · intro j
    apply le_sub_comm.mp
    refine (front_le k₁ a h j).trans (max_le (sub_nonneg.mpr (front_le _ _ _ _)) ?_)
    exact sub_le_sub (sub_le_self _ (front_nonneg hx j)) le_rfl

#print axioms taken_spec
end WTAP.Orders
