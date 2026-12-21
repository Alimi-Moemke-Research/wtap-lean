module

public import Uniform.Frontier.PlacementGrid

@[expose] public section

/-!
Maintain both prefix invariants while assigning the marks in order
of nondecreasing value. The real assignment is witnessed by the actual
columns computed on the integer grid.
-/
namespace WTAP.Frontier.Placement
open Finset WTAP.Orders

theorem flip_order (j i : Bin) : behind j < behind i ↔ ahead i < ahead j := by
  simp only [behind,ahead,Fin.val_rev]
  omega

theorem width_nonneg (j : Bin) : 0 ≤ width j := by norm_num [width]

theorem width_total : ∑ j : Bin, width j = 1 := by norm_num [width,Bin]

theorem first_inj : Function.Injective ahead := Fin.val_injective

theorem last_inj : Function.Injective behind :=
  Fin.val_injective.comp Fin.rev_involutive.injective

variable {n d : ℕ} {k l : Fin n → ℕ}

theorem assign (hd : 24 ∣ d) (hk : Function.Injective k) (hl : Function.Injective l)
    (w : Bin → ℝ) (D : Finset (Fin n) → ℝ)
    (js : List Bin) (hn : js.Nodup) (hsort : js.Pairwise fun i j => w i ≤ w j)
    (x : Fin n → ℝ) (hx : ∀ o, 0 ≤ x o) (hs : ∑ j ∈ js.toFinset, width j = ∑ o, x o)
    (h₁ : Inv k (fun A => front ahead width (D A)) js.toFinset x)
    (h₂ : Inv l (fun A => front behind width (D A)) js.toFinset x)
    {a : Vec} (ha : Represents d x a) :
    ∃ Q : Fin n → Bin → ℝ,
      (∀ j ∈ js.toFinset, Represents d (fun o => Q o j) (column js (state d a k l) j.val)) ∧
      (∀ o j, 0 ≤ Q o j) ∧ (∀ o, ∑ j ∈ js.toFinset, Q o j = x o) ∧
      (∀ j ∈ js.toFinset, ∑ o, Q o j = width j) ∧
      Dom k (fun A => front ahead width (D A)) js.toFinset x w Q ∧
      Dom l (fun A => front behind width (D A)) js.toFinset x w Q ∧
      (∑ j ∈ js.toFinset, entries (fun o => Q o j)) ≤ entries x + 3 * js.toFinset.card := by
  induction js generalizing x a with
  | nil =>
    rw [List.toFinset_nil,sum_empty] at hs
    have he : x = fun _ => 0 := by
      funext o
      exact le_antisymm ((single_le_sum (f := x) (fun j _ => hx j) (mem_univ o)).trans
        hs.symm.le) (hx o)
    subst x
    exact ⟨fun _ _ => 0, by simp [Dom]⟩
  | cons i js ih =>
    let s := (i :: js).toFinset
    have hi : i ∈ s := by simp [s]
    obtain ⟨hnot,nd⟩ := List.nodup_cons.mp hn
    obtain ⟨hle,htail⟩ := List.pairwise_cons.mp hsort
    have hmin : ∀ j ∈ s, w i ≤ w j := by
      intro j hj
      rcases List.mem_cons.mp (List.mem_toFinset.mp hj) with rfl|h
      · exact le_rfl
      · exact hle j h
    have he : s.erase i = js.toFinset := by
      rw [show s = insert i js.toFinset from List.toFinset_cons,
        erase_insert (mt List.mem_toFinset.mp hnot)]
    let u := taken k l x (protect ahead width s i) (protect behind width s i) (width i)
    obtain ⟨hu,hus,hr₁,hr₂,hcut⟩ := taken_spec hk hl hx
      (protect_nonneg ahead width_nonneg s i) (protect_nonneg behind width_nonneg s i)
      (width_nonneg i) ((protect_add first_inj flip_order width hi).trans hs)
    change ∑ o, u o = width i at hus
    have hnext : ∀ o, 0 ≤ x o - u o := fun o => (front_nonneg hx o).trans (hr₁ o)
    have hs' : ∑ j ∈ s.erase i, width j = ∑ o, (x o - u o) := by
      rw [sum_sub_distrib, hus, ← hs]
      exact sum_erase_eq_sub hi
    have hk' := keep_inv hk first_inj width_nonneg D hi hx hu hus hr₁ h₁
    have hl' := keep_inv hl last_inj width_nonneg D hi hx hu hus hr₂ h₂
    have ht := ha.slice_eq hd k l s i
    have hr := ha.residual_eq ht hnext
    specialize ih nd htail (fun o => x o - u o) hnext
    rw [← he] at ih
    obtain ⟨Q,hshow,hQ,hrows,hcols,hd₁,hd₂,hsize⟩ := ih hs' hk' hl' hr
    refine ⟨extend i u Q, ?_, ?_, ?_, ?_, extend_dom hi hmin h₁ hd₁, extend_dom hi hmin h₂ hd₂, ?_⟩
    · intro j hj
      rw [column]
      by_cases hj' : j = i
      · subst j
        simp only [extend]
        exact ht
      · rw [ite_eq_right (mt Fin.ext hj')]
        simp only [extend,ite_eq_right hj']
        exact hshow j (mem_erase.mpr ⟨hj',hj⟩)
    · intro o j
      unfold extend
      split
      · exact hu o
      · exact hQ o j
    · intro o
      have hh : ∑ j ∈ s.erase i, extend i u Q o j = ∑ j ∈ s.erase i, Q o j := by
        refine sum_congr rfl fun j hj => ?_
        simp only [extend, ite_eq_right (mem_erase.mp hj).1]
      rw [← add_sum_erase s _ hi, hh, hrows]
      simp [extend]
    · intro j hj
      by_cases h : j = i
      · subst j
        simp [extend,hus]
      · simp only [extend,ite_eq_right h]
        exact hcols j (mem_erase.mpr ⟨h,hj⟩)
    · have hh : (∑ j ∈ s.erase i, entries (fun o => extend i u Q o j)) =
          ∑ j ∈ s.erase i, entries (fun o => Q o j) := by
        refine sum_congr rfl fun j hj => ?_
        simp only [extend, ite_eq_right (mem_erase.mp hj).1]
      rw [← add_sum_erase s (fun j => entries (fun o => extend i u Q o j)) hi, hh]
      simp only [extend,ite_true]
      have hcard := card_erase_add_one hi
      change entries u + (∑ j ∈ s.erase i, entries (fun o => Q o j)) ≤ entries x + 3 * s.card
      change entries u + entries (fun j => x j - u j) ≤ entries x + 3 at hcut
      omega

#print axioms assign
end WTAP.Frontier.Placement
