module

public import Run.RowsChoice

@[expose] public section

/-! Propagating the selected profile down a branch always preserves the
domain of its bonus since activation mass cannot increase along the branch.
The fallback profile has domain one, so it remains valid at unrelated clocks. -/
noncomputable section
namespace WTAP.Frontier.RowCalc
open WTAP.Time Trimming Price BinaryEnvelope Finset

variable {t : Slices} {s : ℕ → Bool → Side g}

private theorem test_of_code {n : ℕ} (ht : Checked t) (p : Prices t s)
    (a : Key) (hb : a.1 < t.base.B) (c : Counts n) (v : Fin n) (h : c.q v.val ≤ limit t a) :
    Test (side s a) (c.a v.val) (t.Y (c.r v.val) (c.q v.val) - μ*c.q v.val)
      (drop (fun z => t.Y z (c.q v.val)) μ (price t a (c.q v.val)) (c.r v.val) (c.a v.val)) := by
  have H := ht.certificate
  have hq := c.qn _ v.isLt
  have hp := (p.bonus _ hb a.2).nonneg _ hq h
  rcases (c.an _ v.isLt).eq_or_lt with hz | ha
  · rw [← hz]
    intro u _
    simpa only [drop,add_zero,sub_self,mul_zero,zero_mul,zero_add,min_eq_left hp,price] using
      (le_max_right (t.Y (c.r v.val) (c.q v.val) - μ*c.q v.val - u) 0)
  · have hqr : c.q v.val ∈ Set.Icc (0:ℝ) 1 := ⟨hq, (c.qr _ v.isLt).trans
      ((le_add_of_nonneg_right ha.le).trans (c.cap _ v.isLt))⟩
    exact diagonal (side s a) (fun z => t.Y z (c.q v.val)) H.hμ hp hq
      (H.cont _ hqr) (H.upper _ hqr) (fun r b => p.diagonal _ hb a.2 _ r b hq h)
      (c.qr _ v.isLt) ha (c.cap _ v.isLt)

variable (I : Input)

theorem code_valid (ht : Checked t) (p : Prices t s) (hd : Degree I)
    (e : Fin I.e) (v : Raw.Vertices I) :
    (code t I e v.val).1 < t.base.B ∧
      (realCounts I e).q v.val ≤ limit t (code t I e v.val) := by
  have hp : ∀ q : RealPiece I, 0 ≤ Trim.size q := fun q => (Trim.size_pos q).le
  have hdom (u : Raw.Vertices I) (h : Below (Raw.tree I) v u) :
      ∀ a, (Raw.tree I).src a = u → (code t I a v.val).1 < t.base.B ∧
        mass I v a ≤ limit t (code t I a v.val) := by
    induction h with
    | self =>
      intro a he
      rw [code_first t I v a he]
      exact (fork_spec I v ht p hd).fits a (mem_filter.mpr ⟨mem_univ _,he⟩)
    | down i hb ih =>
      intro a he
      have hne : (Raw.tree I).dst i ≠ v := (hb.le.trans_lt ((Raw.tree I).down i)).ne'
      rw [code_along t I v i a he hne]
      exact ⟨(ih i rfl).1,(old_along _ _ hp (retained I) v he hne).trans (ih i rfl).2⟩
  by_cases h : Below (Raw.tree I) v ((Raw.tree I).src e)
  · rw [← old_eq_counts _ _ _ _ _ ((aligned I).activation e) h]
    exact hdom _ h e rfl
  · rw [code_off t I v e h]
    let hc := realCounts I e
    have hu : hc.q v.val ≤ 1 := (hc.qr _ v.isLt).trans
      ((le_add_of_nonneg_right (hc.an _ v.isLt)).trans (hc.cap _ v.isLt))
    exact ⟨(fallback_spec ht).valid,hu.trans ((fallback_spec ht).bounds ht p).1⟩

theorem computed_rows (ht : Checked t) (p : Prices t s) (hd : Degree I) :
    Sliced.Rows (Events.pieceArms I) (realCounts I) μ k t.Y
      (fun e i => side s (code t I e i)) (fun e i => price t (code t I e i)) := by
  have hv := code_valid I ht p hd
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e v
    obtain ⟨hb,hq⟩ := hv e v
    exact (Sliced.domain (p.bonus _ hb _) (p.diagonal _ hb _) hq).1
  · intro v i e he hne
    rw [code_along t I v i e he hne]
  · intro v
    rw [flow,← sum_filter]
    refine le_trans (le_of_eq ?_) (fork_spec I v ht p hd).budget
    apply sum_congr rfl
    intro e he
    have hg := (mem_filter.mp he).2
    have hb : Below (Raw.tree I) v ((Raw.tree I).src e) := hg.symm ▸ Below.self
    rw [code_first t I v e hg,← old_eq_counts _ _ _ _ _ ((aligned I).activation e) hb]
  · intro e v
    exact test_of_code ht p _ (hv e v).1 _ _ (hv e v).2
  · intro v l hbirth e d he hd'
    subst v
    let A := Events.pieceArms I
    obtain ⟨i,hi,hi',heq⟩ := code_used A (code t I) (code_along t I) l false he
    obtain ⟨j,hj,hj',hdq⟩ := code_used A (code t I) (code_along t I) l true hd'
    have hne : i ≠ j := by
      rintro rfl
      exact (A.separate l i hi).elim hi' hj'
    rw [heq,hdq,code_first t I _ i hi,code_first t I _ j hj]
    exact (fork_spec I _ ht p hd).paired i (mem_filter.mpr ⟨mem_univ _,hi⟩)
      j (mem_filter.mpr ⟨mem_univ _,hj⟩) hne

end WTAP.Frontier.RowCalc
end
