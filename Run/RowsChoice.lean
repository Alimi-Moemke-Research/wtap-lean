module

public import Run.RowsPath

@[expose] public section

/-! The two outgoing branches receive opposite envelopes. The larger
activation mass is padded to half if needed. By the total mass bound
the smaller branch fits the complementary domain. -/
noncomputable section
namespace WTAP.Frontier.RowCalc
open WTAP.Time ScheduleData Trimming Price BinaryEnvelope Finset

abbrev side (s : ℕ → Bool → Side g) (a : Key) := s a.1 a.2
abbrev price (t : Slices) (a : Key) := pay t a.1 a.2
abbrev limit (t : Slices) (a : Key) := quota t a.1 a.2

structure Chosen {E : Type} (t : Slices) (s : ℕ → Bool → Side g) (S : Finset E)
    (m : E → ℝ) (r : E → Key) : Prop where
  fits : ∀ i ∈ S, (r i).1 < t.base.B ∧ m i ≤ limit t (r i)
  budget : (∑ i ∈ S, price t (r i) (m i)) ≤ k
  paired : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    BinaryEnvelope.Compatible (side s (r i)) (side s (r j))

variable {t : Slices} {s : ℕ → Bool → Side g}

theorem choose_pair {E : Type} [DecidableEq E] (ht : Checked t) (hs : Prices t s)
    (S : Finset E) (hd : S.card ≤ 2) (m : E → ℝ) (r : E → Key)
    (hn : ∀ i, 0 ≤ m i) (hm : ∑ i ∈ S, m i ≤ 1) {w : E} (hw : w ∈ S)
    (hw' : ∀ i ∈ S, m i ≤ m w) {b : ℕ} (hf : Fits t b (max (1/2) (m w)))
    (hr : ∀ i, r i = (b,decide (i ≠ w))) : Chosen t s S m r := by
  let z := max (1/2) (m w)
  have he : m w ≤ z := le_max_right _ _
  have hx : m w + ∑ i ∈ S.erase w, m i ≤ 1 := (add_sum_erase S m hw).le.trans hm
  have hz : z ≤ 1 := max_le (by norm_num)
    ((single_le_sum (f := m) (fun i _ => hn i) hw).trans hm)
  have hl (i : E) (hi : i ∈ S.erase w) : m i ≤ 1 - z := by
    have hu := single_le_sum (f := m) (fun j _ => hn j) hi
    have hy := hw' _ (mem_erase.mp hi).2
    rw [le_sub_iff_add_le,add_comm]
    exact (add_le_add (max_le (by linarith only [hx,hu,hy] : (1:ℝ)/2 ≤ 1-m i)
      (by linarith only [hx,hu] : m w ≤ 1-m i)) le_rfl).trans_eq (sub_add_cancel _ _)
  have hrw : r w = (b,false) := by simp [hr]
  have hri (i : E) (hi : i ≠ w) : r i = (b,true) := by simp [hr,hi]
  have hc : (S.erase w).card ≤ 1 := by rw [card_erase_of_mem hw]; omega
  obtain ⟨hl₀,hr₀,hbudget,hcomp⟩ := hf.bounds ht hs
  refine ⟨?_,?_,?_⟩
  · intro i hi
    by_cases h : i = w
    · subst i
      rw [hrw]
      exact ⟨hf.valid,he.trans hl₀⟩
    · rw [hri i h]
      exact ⟨hf.valid,(hl i (mem_erase.mpr ⟨h,hi⟩)).trans hr₀⟩
  · rw [← add_sum_erase _ _ hw,hrw]
    refine le_trans (add_le_add ((hs.bonus _ hf.valid false).mono (hn w) he hl₀) ?_) hbudget
    rcases (show (S.erase w).card = 0 ∨ (S.erase w).card = 1 by omega) with hz'|ho
    · rw [card_eq_zero.mp hz',sum_empty]
      exact (hs.bonus _ hf.valid true).nonneg _ (sub_nonneg.mpr hz) hr₀
    · obtain ⟨i,hi⟩ := card_eq_one.mp ho
      have hu : i ∈ S.erase w := hi.symm ▸ mem_singleton_self _
      rw [hi,sum_singleton,hri i (mem_erase.mp hu).1]
      exact (hs.bonus _ hf.valid true).mono (hn _) (hl i hu) hr₀
  · intro i hi j hj hne
    by_cases h : i = w
    · subst i
      rw [hrw,hri j hne.symm]
      exact hcomp
    · by_cases h' : j = w
      · subst j
        rw [hrw,hri i h]
        exact hcomp.symm
      · exact False.elim (hne (card_le_one_iff.mp hc
          (mem_erase.mpr ⟨h,hi⟩) (mem_erase.mpr ⟨h',hj⟩)))

variable (I : Input) (v : Raw.Vertices I)

def outgoing := univ.filter fun e => (Raw.tree I).src e = v
abbrev mass (e : Fin I.e) := oldMass (Events.pieceArms I) Trim.size e v
abbrev load (e : Fin I.e) := Selection.load (context I.raw) v.val e.val

theorem aligned : Aligned (Events.pieceArms I) Trim.size (realCounts I) :=
  ⟨Geometry.d_eq (Raw.realArms I) (Raw.realCut I) (Raw.key_injective I),
    Geometry.a_le (Raw.realArms I) (Raw.realCut I) (Raw.key_injective I)⟩

theorem retained : Retained (Events.pieceArms I) :=
  Geometry.retained (Raw.realArms I) (Raw.realCut I) (Raw.realOrdered I)

theorem load_eq {e : Fin I.e} (he : e ∈ outgoing I v) :
    ((table I).D:ℝ) * mass I v e = load I v e := by
  have hs := (mem_filter.mp he).2
  have hb : Below (Raw.tree I) v ((Raw.tree I).src e) := hs.symm ▸ Below.self
  rw [load, Selection.load_spec, Selection.old, ite_eq_left hs, mass,
    old_eq_counts _ _ _ _ _ ((aligned I).activation e) hb]
  have h := (realCounts_spec I e v).2.2
  rw [counts_spec I e v] at h
  have hd : (materialize I.raw).1 = (table I).D := by rw [materialize_spec]
  rw [hd] at h
  exact h

set_option maxHeartbeats 1400000 in
theorem leader_spec (h : (outgoing I v).Nonempty) :
    ∃ w ∈ outgoing I v, leader (context I.raw) v.val = w.val ∧
      ∀ e ∈ outgoing I v, mass I v e ≤ mass I v w := by
  obtain ⟨i,hi,hu⟩ := (outgoing I v).exists_max_image (load I v) h
  have src (e : Fin I.e) : source (context I.raw).1 e.val = ((Raw.tree I).src e).val :=
    source_eq I e
  have hb : best (context I.raw) v.val i.val = true := by
    rw [best,src,(mem_filter.mp hi).2]
    refine Bool.and_eq_true_iff.mpr ⟨by simp,List.all_eq_true.mpr ?_⟩
    intro j hj
    have hj' : j < I.e := by rw [Selection.size] at hj; exact List.mem_range.mp hj
    let e : Fin I.e := ⟨j,hj'⟩
    apply decide_eq_true
    change load I v e ≤ load I v i
    by_cases he : (Raw.tree I).src e = v
    · exact hu e (mem_filter.mpr ⟨mem_univ _,he⟩)
    · rw [load,Selection.load_spec,Selection.old,ite_eq_right he]; exact Nat.zero_le _
  obtain ⟨hk,hy⟩ := first_hit (n := edges (context I.raw).1) (p := best (context I.raw) v.val)
    ⟨i.val,by rw [Selection.size];exact i.isLt,hb⟩
  have hc : leader (context I.raw) v.val < I.e := by rw [← Selection.size];exact hk
  let w : Fin I.e := ⟨_,hc⟩
  change best (context I.raw) v.val w.val = true at hy
  rw [best,src,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Selection.size] at hy
  have hw : w ∈ outgoing I v := mem_filter.mpr ⟨mem_univ _,Fin.ext hy.1⟩
  refine ⟨w,hw,rfl,?_⟩
  intro e he
  have hp : (0:ℝ) < (table I).D := Nat.cast_pos.mpr (table I).positive
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [load_eq I v he,load_eq I v hw,Nat.cast_le]
  exact of_decide_eq_true (hy.2 e.val (List.mem_range.mpr e.isLt))

theorem fork_spec (h : Checked t) (p : Prices t s) (hd : Degree I) :
    Chosen t s (outgoing I v) (mass I v) (atFork t I v) := by
  rcases (outgoing I v).eq_empty_or_nonempty with hn | hex
  · rw [hn]
    refine ⟨by simp,?_,by simp⟩
    rw [sum_empty]
    exact h.certificate.hk
  obtain ⟨w,hw,he,hmax⟩ := leader_spec I v hex
  have hp : ∀ q : RealPiece I, 0 ≤ Trim.size q := fun q => (Trim.size_pos q).le
  have hnn : ∀ e, 0 ≤ mass I v e := fun e => old_nonneg _ _ hp e v
  have hm : ∑ e ∈ outgoing I v, mass I v e ≤ 1 := by
    rw [outgoing,sum_filter]
    exact entering_unit _ _ hp (retained I) (fun e => ((aligned I).unit e).le) v
  have hu : mass I v w ≤ 1 := (single_le_sum (f := mass I v) (fun e _ => hnn e) hw).trans hm
  apply choose_pair h p _ (hd v) _ _ hnn hm hw hmax (bin_spec h (table I).positive hu (load_eq I v hw))
  intro e
  simp only [atFork,fork,he,Selection.grid,load]
  by_cases hn : e = w
  · simp [hn]
  · simp [hn,mt Fin.ext hn]

end WTAP.Frontier.RowCalc
end
