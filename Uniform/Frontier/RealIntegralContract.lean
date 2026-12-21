module

public import Uniform.Frontier.RealIntegralCore

@[expose] public section


/-! # Contracting a tight odd set in a signed degree system

Labels are kept on both subproblems. The new row has demand one. A
label touches this row precisely when it meets the contracted set an
odd number of times, irrespective of the signs at its ends.
-/

namespace WTAP.Local.Signed
open Finset
open scoped Classical
noncomputable section

variable {V K : Type} [Fintype K] [DecidableEq V]
  {H S : Finset V} {A : K → V → ℤ} {b : V → ℤ} {x : K → ℝ} {a : V}

omit [DecidableEq V] in
/-- Restriction to S discards only equations and cuts. -/
theorem restrict_degree (hA : Sparse H A) (hx : Feasible H A b x) (hS : S ⊆ H) :
    Sparse S A ∧ Feasible S A b x := by
  refine ⟨⟨fun l v hv => hA.1 l v (hS hv), ?_⟩,
    ⟨hx.nonneg, fun v hv => hx.eq v (hS hv),fun T h => hx.odd T (h.trans hS)⟩⟩
  exact fun l => (card_le_card (filter_subset_filter _ hS)).trans (hA.2 l)

omit [DecidableEq V] in
private theorem odd_has_support {f : V → ℤ} (h : Odd (∑ v ∈ S, f v)) :
    ∃ v ∈ S, f v ≠ 0 := by
  by_contra hn
  push Not at hn
  rw [sum_eq_zero hn] at h
  exact (by simp : ¬ Odd (0:ℤ)) h

private theorem meets_both_cross (hA : Sparse H A) (hS : S ⊆ H)
    (v : V) (hv : v ∈ H \ S) (l : K) (hi : inside A S l) (hn : A l v ≠ 0) :
    l ∈ crossingLabels A S := by
  obtain ⟨u,hu,hu'⟩ := hi
  obtain ⟨hv',hv''⟩ := mem_sdiff.mp hv
  have huv : u ≠ v := fun h => hv'' (h ▸ hu)
  have he : ∑ t ∈ S, A l t = A l u := by
    refine sum_eq_single_of_mem u hu ?_
    intro z hz hzu
    by_contra hne
    have hzv : z ≠ v := fun h => hv'' (h ▸ hz)
    have hsub : ({z,u,v} : Finset V) ⊆ H.filter (fun t => A l t ≠ 0) := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · exact mem_filter.mpr ⟨hS hz,hne⟩
      · exact mem_filter.mpr ⟨hS hu,hu'⟩
      · exact mem_filter.mpr ⟨hv',hn⟩
    have hcard : ({z,u,v} : Finset V).card = 3 := by simp [hzu,hzv,huv]
    have := (card_le_card hsub).trans (hA.2 l)
    omega
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rw [he, Int.odd_iff]
  have h := hA.1 l u (hS hu)
  omega

private theorem lift_cut {T : Finset V} (hS : S ⊆ H)
    (hT : T ⊆ insert a (H \ S)) :
    ∃ U ⊆ H, ∀ f g : V → ℤ, (Odd (g a) ↔ Odd (∑ v ∈ S, f v)) →
        (∀ v ∈ H \ S, g v = f v) → (Odd (∑ v ∈ T, g v) ↔ Odd (∑ v ∈ U, f v)) := by
  by_cases ht : a ∈ T
  · have hout : T.erase a ⊆ H \ S := fun v hv =>
      (mem_insert.mp (hT (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
    have hd : Disjoint S (T.erase a) := disjoint_left.mpr fun _ hv hv' =>
      (mem_sdiff.mp (hout hv')).2 hv
    refine ⟨S ∪ T.erase a, union_subset hS (hout.trans sdiff_subset), ?_⟩
    intro f g hpar ho
    have heq : ∑ v ∈ T.erase a, g v = ∑ v ∈ T.erase a, f v :=
      sum_congr rfl fun v hv => ho v (hout hv)
    rw [← add_sum_erase T g ht, sum_union hd, heq]
    rw [Int.odd_iff,Int.odd_iff] at hpar ⊢
    omega
  · have hout : T ⊆ H \ S := by
      intro v hv
      exact (mem_insert.mp (hT hv)).resolve_left (fun he => ht (he ▸ hv))
    refine ⟨T, hout.trans sdiff_subset, ?_⟩
    intro f g _ ho
    rw [sum_congr rfl (fun v hv => ho v (hout hv))]


/-- Contract a tight set, leaving variables on the same label type.
An arbitrary vertex of the tight set now represents the whole set. -/
theorem contract (hA : Sparse H A) (hx : Feasible H A b x)
    (ht : Tight H A b x S) (hs : 2 ≤ S.card) :
    ∃ (R : Finset V) (A' : K → V → ℤ) (b' : V → ℤ) (a : V),
      R.card < H.card ∧ Sparse R A' ∧ Feasible R A' b' x ∧ a ∈ R ∧
      (∀ l, A' l a = if l ∈ crossingLabels A S then 1 else 0) ∧ b' a = 1 ∧
      (∀ v ∈ H \ S, v ∈ R ∧ b' v = b v ∧ ∀ l, A' l v = A l v) ∧
      (∀ v ∈ H \ S, ∀ l, inside A S l → A l v ≠ 0 → l ∈ crossingLabels A S) := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨hS,hb,hxS⟩ := ht
  let R := insert a (H \ S)
  let A' (l : K) (v : V) : ℤ :=
    if v = a then (if l ∈ crossingLabels A S then 1 else 0) else A l v
  let b' (v : V) : ℤ := if v = a then 1 else b v
  have he (l : K) : A' l a = if l ∈ crossingLabels A S then 1 else 0 := by simp [A']
  have hb' : b' a = 1 := by simp [b']
  have ho : ∀ v ∈ H \ S, v ∈ R ∧ b' v = b v ∧ ∀ l, A' l v = A l v := by
    intro v hv
    have hne : v ≠ a := fun e => (mem_sdiff.mp hv).2 (e.symm ▸ ha)
    exact ⟨mem_insert_of_mem hv,ite_eq_right hne,fun l => ite_eq_right hne⟩
  have hcard : R.card < H.card := by
    have h := card_insert_le a (H \ S)
    rw [card_sdiff_of_subset hS] at h
    have hh := card_le_card hS
    unfold R
    omega
  refine ⟨R,A',b',a,hcard,?_,?_,mem_insert_self _ _,he,hb',ho,meets_both_cross hA hS⟩
  · constructor
    · intro l v hv
      rcases mem_insert.mp hv with rfl|hvo
      · rw [he]; split <;> norm_num
      · rw [(ho v hvo).2.2]
        exact hA.1 l v (mem_sdiff.mp hvo).1
    · intro l
      let F (v : V) := if v ∈ S then a else v
      have hsub : R.filter (fun v => A' l v ≠ 0) ⊆
          (H.filter (fun v => A l v ≠ 0)).image F := by
        intro v hv
        obtain ⟨hv',hn⟩ := mem_filter.mp hv
        rcases mem_insert.mp hv' with hv'|hvo
        · subst v
          rw [he] at hn
          have hm : l ∈ crossingLabels A S := by
            by_contra h
            exact hn (ite_eq_right h)
          obtain ⟨u,hu,hl⟩ := odd_has_support (mem_filter.mp hm).2
          exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hS hu,hl⟩,ite_eq_left hu⟩
        · rw [(ho v hvo).2.2] at hn
          exact mem_image.mpr ⟨v,mem_filter.mpr ⟨(mem_sdiff.mp hvo).1,hn⟩,
            ite_eq_right (mem_sdiff.mp hvo).2⟩
      exact (card_le_card hsub).trans (card_image_le.trans (hA.2 l))
  · refine ⟨hx.nonneg,?_,?_⟩
    · intro v hv
      rcases mem_insert.mp hv with hv'|hvo
      · subst v
        rw [hb', Int.cast_one, ← hxS]
        unfold eval boundary
        apply sum_congr rfl
        intro l _
        rw [he]
        simp only [crossingLabels,mem_filter,mem_univ,true_and]
        split <;> simp
      · rw [(ho v hvo).2.1, ← hx.eq v (mem_sdiff.mp hvo).1]
        unfold eval
        simp_rw [(ho v hvo).2.2]
    · intro T hT hodd
      obtain ⟨U,hU,lifted⟩ := lift_cut hS hT
      have hodd' : Odd (∑ v ∈ U, b v) := by
        exact (lifted b b' (by rw [hb']; simp [hb]) (fun v hv => (ho v hv).2.1)).mp hodd
      rw [show boundary A' x T = boundary A x U from ?_]
      · exact hx.odd U hU hodd'
      · unfold boundary
        apply sum_congr rfl
        intro l _
        have heq : Odd (A' l a) ↔ Odd (∑ v ∈ S, A l v) := by
          rw [he]
          simp only [crossingLabels,mem_filter,mem_univ,true_and]
          by_cases h : Odd (∑ v ∈ S, A l v) <;> simp [h]
        simp only [lifted (A l) (A' l) heq (fun v hv => (ho v hv).2.2 l)]

end
end WTAP.Local.Signed

