module

public import Uniform.Frontier.RealRepair

@[expose] public section

/-!
Repair with a prescribed ranking. The table implementation may break
ties by input position. The argument from WTAP.Repair needs only the
strict order of the numbers of hits on positive atoms and the placement
of all zero atoms after the support.
-/
noncomputable section
namespace WTAP
open Finset
open scoped Classical

variable {E L : Type} [Fintype L]

def Transfer.prefix (D : Law L) (r : Finset L → ℕ) (b : ℝ) : Transfer D :=
  ⟨Orders.front r D.p b, Orders.front_nonneg D.nonneg, Orders.front_le _ _ _⟩

theorem ranked_initial {path : L → Finset E} {allowed : Finset L} {seg : Finset E}
    {D : Law L} (hd : Uses D allowed) (h : Nested path allowed seg)
    (r : Finset L → ℕ) (hpos : ∀ s t, 0 < D.p s → r t < r s → 0 < D.p t)
    (hmono : ∀ s t, 0 < D.p s → 0 < D.p t →
      (seg.filter (covered path s)).card < (seg.filter (covered path t)).card → r s < r t) :
    ∀ e ∈ seg, Orders.Initial r (absent D path e) := by
  let hits := fun s => seg.filter (covered path s)
  intro e he s hs t hts
  obtain ⟨hp,hm⟩ := (mem_filter.mp hs).2
  have ht := hpos s t hp hts
  refine mem_filter.mpr ⟨mem_univ _,ht,?_⟩
  intro hit
  have sub : hits s ⊂ hits t := by
    constructor
    · intro f hf
      obtain ⟨hf',i,hi,hif⟩ := mem_filter.mp hf
      refine mem_filter.mpr ⟨hf',?_⟩
      rcases h e he f hf' with hef|hfe
      · obtain ⟨j,hj,hje⟩ := hit
        exact ⟨j,hj,hef j (hd t ht hj) hje⟩
      · exact (hm ⟨i,hi,hfe i (hd s hp hi) hif⟩).elim
    · intro hback
      exact hm (mem_filter.mp (hback (mem_filter.mpr ⟨he,hit⟩))).2
  exact hts.not_ge (hmono s t hp ht (card_lt_card sub)).le

theorem ranked_repair {path : L → Finset E} {allowed : Finset L} {seg : Finset E}
    {D : Law L} (hd : Uses D allowed) (h : Nested path allowed seg)
    (l : L) (hl : l ∈ allowed) (hseg : seg ⊆ path l) (b : ℝ) (hb : 0 ≤ b)
    (r : Finset L → ℕ) (hr : Function.Injective r)
    (hpos : ∀ s t, 0 < D.p s → r t < r s → 0 < D.p t)
    (hmono : ∀ s t, 0 < D.p s → 0 < D.p t →
      (seg.filter (covered path s)).card < (seg.filter (covered path t)).card → r s < r t) :
    let T := Transfer.prefix D r b
    let D' := T.buy l
    Uses D' allowed ∧
     (∀ j, D'.marg j ≤ D.marg j + if j = l then b else 0) ∧
     (∀ e, D'.miss path e ≤ D.miss path e) ∧
     ∀ e ∈ seg, D'.miss path e = max (D.miss path e - b) 0 := by
  intro T D'
  have hinit := ranked_initial hd h r hpos hmono
  have hw : ∑ s, T.w s ≤ b := by
    refine le_trans (Orders.sum_front hr D.nonneg hb univ
      (fun _ _ _ _ => mem_univ _)).le ?_
    exact min_le_right _ _
  refine ⟨hd.buy T hl,?_, T.preserves l path,?_⟩
  · intro j
    apply (T.marg l j).trans
    by_cases hj : j = l
    · rw [ite_eq_left hj,ite_eq_left hj]; exact add_le_add_right hw _
    · rw [ite_eq_right hj,ite_eq_right hj]
  · intro e he
    have hm : ∑ s ∈ absent D path e, D.p s = D.miss path e := by
      rw [sum_absent D path e D.p D.nonneg (fun _ => le_rfl),sum_filter,Law.miss]
      apply sum_congr rfl
      intro i _
      by_cases hh : covered path i e <;> simp [hh]
    have eq : ∑ s ∈ absent D path e, T.w s = min (D.miss path e) b := by
      rw [← hm]
      exact Orders.sum_front hr D.nonneg hb _ (hinit e he)
    rw [T.on_path l path e (hseg he),← sum_absent D path e _ T.nonneg T.cap,eq]
    rcases le_total (D.miss path e) b with le|le
    · rw [min_eq_left le,max_eq_right (sub_nonpos.mpr le),sub_self]
    · rw [min_eq_right le,max_eq_left (sub_nonneg.mpr le)]

#print axioms ranked_repair
end WTAP
end
