module

public import Uniform.Frontier.RealOdd
public import Uniform.Frontier.RealIntegral
public import Uniform.Frontier.RealGeometry

@[expose] public section


/-! # Exact shared coverage at a binary apex

The two classes of rows are laminar. On any set of rows, alternating
signs in each class give signed column sums in {-1,0,1}. Consequently
the odd-cut constraints already follow from the ordinary cover constraints.
We retain the existing signed integrality theorem and improve the hit
probability to the full capped load. -/

noncomputable section
namespace WTAP.Local.Binary
open Finset
open scoped Classical

variable {E L : Type} [DecidableEq E] [Fintype L]

def row (P : L → Finset E) (e : E) : Finset L := univ.filter (fun l => e ∈ P l)

def TwoLaminar (P : L → Finset E) : Prop :=
  ∃ c : E → Bool, ∀ e f, c e = c f → ∀ l, e ∈ P l → f ∈ P l →
    row P e ⊆ row P f ∨ row P f ⊆ row P e

/-- Assign signs on one class of rows. Add a smallest row last.
All its columns have the same residual sum. -/
private theorem alternate (P : L → Finset E) (B : Finset E)
    (h : ∀ e ∈ B, ∀ f ∈ B, ∀ l, e ∈ P l → f ∈ P l →
      row P e ⊆ row P f ∨ row P f ⊆ row P e) :
    ∃ s : E → ℤ, (∀ e, s e = 1 ∨ s e = -1) ∧
      ∀ l, let a := ∑ e ∈ B, if e ∈ P l then s e else 0
           a = 0 ∨ a = 1 := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl | hn
    · exact ⟨fun _ => 1, fun _ => .inl rfl, by simp⟩
    obtain ⟨e, he, hmin⟩ := B.exists_min_image (fun e => (row P e).card) hn
    obtain ⟨s, hs, hsum⟩ := ih _ (erase_ssubset he) (fun i hi j hj =>
      h i (mem_erase.mp hi).2 j (mem_erase.mp hj).2)
    let w (l : L) := ∑ f ∈ B.erase e, if f ∈ P l then s f else 0
    have common (i j : L) (hi : e ∈ P i) (hj : e ∈ P j) : w i = w j := by
      apply sum_congr rfl
      intro f hf
      have hfb := (mem_erase.mp hf).2
      have sub (a : L) (ha : e ∈ P a) (hfa : f ∈ P a) : row P e ⊆ row P f := by
        rcases h e he f hfb a ha hfa with hh | hh
        · exact hh
        · exact (eq_of_subset_of_card_le hh (hmin _ hfb)).symm.subset
      have equiv : f ∈ P i ↔ f ∈ P j := by
        constructor
        · intro hfi
          exact (mem_filter.mp (sub i hi hfi (mem_filter.mpr ⟨mem_univ _, hj⟩))).2
        · intro hfj
          exact (mem_filter.mp (sub j hj hfj (mem_filter.mpr ⟨mem_univ _, hi⟩))).2
      simp only [equiv]
    let b : ℤ := if ∃ j, e ∈ P j ∧ w j = 1 then -1 else 1
    let s' := fun f => if f = e then b else s f
    refine ⟨s', ?_, ?_⟩
    · intro f
      unfold s' b
      split
      · split <;> simp
      · exact hs f
    · intro l
      have hh : (∑ f ∈ B, if f ∈ P l then s' f else 0) =
          (if e ∈ P l then b else 0) + w l := by
        rw [← add_sum_erase _ _ he]
        congr 1
        · simp [s']
        · apply sum_congr rfl
          intro f hf
          simp [s', (mem_erase.mp hf).1]
      dsimp only
      rw [hh]
      by_cases hl : e ∈ P l
      · rw [ite_eq_left hl]
        unfold b
        split
        next hex =>
          obtain ⟨j, hj, hj'⟩ := hex
          rw [common l j hl hj, hj']
          norm_num
        next hex =>
          have hz : w l = 0 := (hsum l).resolve_right (fun h => hex ⟨l, hl, h⟩)
          simp [hz]
      · rw [ite_eq_right hl, zero_add]
        exact hsum l

/-- The two side sums differ by at most one. -/
private theorem signs {P : L → Finset E} (h : TwoLaminar P) (B : Finset E) :
    ∃ s : E → ℤ, (∀ e, s e = 1 ∨ s e = -1) ∧
      ∀ l, -1 ≤ ∑ e ∈ P l ∩ B, s e ∧ ∑ e ∈ P l ∩ B, s e ≤ 1 := by
  obtain ⟨c, hc⟩ := h
  let p := fun e => c e = true
  obtain ⟨a, ha, hA⟩ := alternate P (B.filter p) (by
    intro e he f hf
    exact hc e f ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm))
  obtain ⟨b, hb, hB⟩ := alternate P (B.filter (fun e => ¬p e)) (by
    intro e he f hf
    have hx : c e = false := Bool.eq_false_iff.mpr (mem_filter.mp he).2
    have hy : c f = false := Bool.eq_false_iff.mpr (mem_filter.mp hf).2
    exact hc e f (hx.trans hy.symm))
  refine ⟨fun e => if p e then a e else -b e, ?_, ?_⟩
  · intro e
    dsimp only
    split
    · exact ha e
    · rcases hb e with h | h <;> simp [h]
  · intro l
    have hsplit : (∑ e ∈ P l ∩ B, if p e then a e else -b e) =
        (∑ e ∈ B.filter p, if e ∈ P l then a e else 0) -
        ∑ e ∈ B.filter (fun e => ¬p e), if e ∈ P l then b e else 0 := by
      rw [inter_comm, ← sum_ite_mem, sum_filter, sum_filter, ← sum_sub_distrib]
      apply sum_congr rfl
      intro e _
      by_cases h : c e = true
      · simp [p,h]
      · by_cases he : e ∈ P l <;> simp [p, Bool.eq_false_iff.mpr h, he]
    rw [hsplit]
    rcases hA l with he|he <;> rcases hB l with hf|hf <;> rw [he,hf] <;> norm_num

private theorem parity (s : E → ℤ) (hs : ∀ e, s e = 1 ∨ s e = -1) (T : Finset E) :
    ∃ k : ℤ, (∑ e ∈ T, s e) = (T.card : ℤ) - 2*k := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert e T he ih =>
    obtain ⟨k, hk⟩ := ih
    rw [sum_insert he, card_insert_of_notMem he, hk]
    rcases hs e with h | h
    · exact ⟨k, by omega⟩
    · exact ⟨k+1, by omega⟩

/-- Reverse every sign together to obtain positive total signed weight on an odd set. -/
private theorem orient {P : L → Finset E} (h : TwoLaminar P) (B : Finset E) (ho : Odd B.card) :
    ∃ s : E → ℤ, (∀ e, s e = 1 ∨ s e = -1) ∧ (1 ≤ ∑ e ∈ B, s e) ∧
      ∀ l, -1 ≤ ∑ e ∈ P l ∩ B, s e ∧ ∑ e ∈ P l ∩ B, s e ≤ 1 := by
  obtain ⟨s, hs, hh⟩ := signs h B
  by_cases hp : 1 ≤ ∑ e ∈ B, s e
  · exact ⟨s, hs, hp, hh⟩
  refine ⟨fun e => -s e, ?_, ?_, ?_⟩
  · intro e
    rcases hs e with h | h <;> simp [h]
  · obtain ⟨k, hk⟩ := parity s hs B
    obtain ⟨j, hj⟩ := ho
    rw [sum_neg_distrib]
    omega
  · intro l
    rw [sum_neg_distrib]
    have := hh l
    omega

private theorem signed_crossing {K : Type} [Fintype K] (Q : K → Finset E)
    {x : K → ℝ} (hx : ∀ l, 0 ≤ x l) (B : Finset E)
    (s : E → ℤ) (hs : ∀ e, s e = 1 ∨ s e = -1)
    (hh : ∀ l, -1 ≤ ∑ e ∈ Q l ∩ B, s e ∧ ∑ e ∈ Q l ∩ B, s e ≤ 1) :
    (∑ e ∈ B, (s e : ℝ) * load Q x e) ≤ crossing Q x B := by
  unfold load crossing
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro l _
  have hx' : (∑ e ∈ B, (s e : ℝ) * (if e ∈ Q l then x l else 0)) =
      (↑(∑ e ∈ Q l ∩ B, s e) : ℝ) * x l := by
    rw [inter_comm, Int.cast_sum, ← sum_ite_mem, sum_mul]
    apply sum_congr rfl
    intro e _
    by_cases h : e ∈ Q l <;> simp [h]
  rw [hx']
  have hl := hh l
  by_cases ho : Odd (Q l ∩ B).card
  · rw [ite_eq_left ho]
    exact mul_le_of_le_one_left (hx l) (by exact_mod_cast hl.2)
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp ho
    obtain ⟨j, hj⟩ := parity s hs (Q l ∩ B)
    have hzero : (∑ e ∈ Q l ∩ B, s e) = 0 := by omega
    rw [ite_eq_right ho, hzero, Int.cast_zero, zero_mul]

/-- Every fractional cover of a two-laminar matrix with the added
singleton columns already satisfies every odd-cut inequality. -/
theorem odd_of_cover [Fintype E] {P : L → Finset E} (h : TwoLaminar P)
    {x : L ⊕ E → ℝ} (hx : ∀ l, 0 ≤ x l) (hc : ∀ e, 1 ≤ load (augment P) x e) :
    OddFeasible (augment P) x := by
  refine ⟨hx, hc, ?_⟩
  intro B hB
  obtain ⟨s, hs, hp, hh⟩ := orient h B hB
  have ha (l : L ⊕ E) :
      -1 ≤ ∑ e ∈ augment P l ∩ B, s e ∧ ∑ e ∈ augment P l ∩ B, s e ≤ 1 := by
    cases l with
    | inl l => exact hh l
    | inr e =>
      change -1 ≤ ∑ i ∈ {e} ∩ B, s i ∧ ∑ i ∈ {e} ∩ B, s i ≤ 1
      by_cases he : e ∈ B
      · rcases hs e with h | h <;> norm_num [he,h]
      · simp [inter_singleton_of_notMem he, inter_comm]
  refine le_trans ?_ (add_le_add (signed_crossing _ hx B s hs ha) le_rfl)
  rw [← sum_add_distrib]
  calc
    (1 : ℝ) ≤ ∑ e ∈ B, (s e : ℝ) := by exact_mod_cast hp
    _ ≤ _ := by
      apply sum_le_sum
      intro e _
      rcases hs e with he | he <;> rw [he] <;> norm_num
      linarith only [hc e]

def complete (P : L → Finset E) (y : L → ℝ) : L ⊕ E → ℝ :=
  Sum.elim y (fun e => 1 - min (load P y e) 1)

theorem load_complete [Fintype E] (P : L → Finset E) (y : L → ℝ) (e : E) :
    load (augment P) (complete P y) e = load P y e + (1 - min (load P y e) 1) := by
  rw [load, Fintype.sum_sum_type]
  simp [augment, complete, load]
  apply sum_congr rfl
  intro l _
  by_cases h : e ∈ P l <;> simp [h]

theorem complete_feasible [Fintype E] {P : L → Finset E} (h : TwoLaminar P)
    {y : L → ℝ} (hy : ∀ l, 0 ≤ y l) : OddFeasible (augment P) (complete P y) := by
  apply odd_of_cover h
  · rintro (l | e)
    · exact hy l
    · exact sub_nonneg.mpr (min_le_right _ _)
  · intro e
    rw [load_complete]
    linarith only [min_le_left (load P y e) 1]

/-- Deleting temporary links from a distribution of augmented covers loses no more
    than the designated failure probability for each edge. -/
theorem project_cover [Fintype E] (P : L → Finset E) (y : L → ℝ) (D : Law (Finset (L ⊕ E)))
    (hcover : ∀ i e, Hits (augment P) (D.out i) e)
    (hbound : ∀ l, D.prob (fun S => l ∈ S) ≤ complete P y l) :
    (∀ l, (D.map project).prob (fun S => l ∈ S) ≤ y l) ∧
    ∀ e, min (load P y e) 1 ≤ (D.map project).prob (fun S => Hits P S e) := by
  constructor
  · intro l
    simp only [Law.prob_map, mem_project]
    exact hbound (Sum.inl l)
  · intro e
    rw [Law.prob_map]
    have h : 1 ≤ D.prob (fun S => Hits P (project S) e) +
        D.prob (fun S => Sum.inr e ∈ S) := by
      unfold Law.prob
      rw [← Law.avg_add, ← D.avg_const 1]
      apply D.avg_mono
      intro i
      rcases hits_or_temporary (hcover i e) with h | h
      · rw [bit_of_true h]
        exact le_add_of_nonneg_right (bit_nonneg _)
      · rw [bit_of_true h]
        exact le_add_of_nonneg_left (bit_nonneg _)
    have ht : D.prob (fun S => Sum.inr e ∈ S) ≤ 1 - min (load P y e) 1 :=
      hbound (Sum.inr e)
    linarith

/-- Lemma 5.1. The input offers need only be nonnegative. The integrality
    hypothesis concerns the extended path family as a whole. -/
theorem commonApex [Fintype E] (P : L → Finset E) (h : TwoLaminar P)
    (hI : OddIntegral (augment P))
    {y : L → ℝ} (hy : ∀ l, 0 ≤ y l) :
    ∃ D : Law (Finset L), (∀ l, D.prob (fun S => l ∈ S) ≤ y l) ∧
      ∀ e, min (load P y e) 1 ≤ D.prob (fun S => Hits P S e) := by
  obtain ⟨D, hc, hb⟩ := erase_multiplicities hI (complete_feasible h hy)
  exact ⟨D.map project, project_cover P y D hc hb⟩

private theorem two_colors (S : Finset E) (h : S.card ≤ 2) :
    ∃ c : E → Bool, ∀ e ∈ S, ∀ f ∈ S, c e = c f → e = f := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · exact ⟨fun _ => false, by simp⟩
  have h1 : (S.erase i).card ≤ 1 := by rw [card_erase_of_mem hi]; omega
  refine ⟨fun e => decide (e = i), ?_⟩
  intro e he f hf hEq
  by_cases hei : e = i
  · have hfi : f = i := by simpa [hei] using hEq.symm
    exact hei.trans hfi.symm
  have hfi : f ≠ i := fun hi => by simp [hi,hei] at hEq
  exact card_le_one.mp h1 e (mem_erase.mpr ⟨hei,he⟩) f (mem_erase.mpr ⟨hfi,hf⟩)

open WTAP.Price WTAP.Geometry
variable {n : ℕ} [Fintype E] {D : Tree (Fin n) E} {I : Type} [Fintype I]

private def branchColor (D : Tree (Fin n) E) (v : Fin n) (c : E → Bool) (e : E) :=
  if h : ∃ g, D.src g = v ∧ Below D (D.dst g) (D.dst e) then c h.choose else false

omit [Fintype L] [DecidableEq E] in
private theorem used_color (A : Arms D L) (c : E → Bool) (v : Fin n) (l : L)
    (hv : A.birth l = v) (j : Bool) (e : E) (he : A.w l j e ≠ 0) :
    ∃ g, branchColor D v c e = c g ∧ D.src g = v ∧ A.w l j g ≠ 0 := by
  subst v
  obtain ⟨hl, ht⟩ := (used_iff A l j e).mp he
  have ha := arm_reachable (A.path _ _) (A.w_nonneg _ _) he
  have h := first_edge (Below.down e ha) (hl.trans_lt (D.down e)).ne
  refine ⟨h.choose, by simp only [branchColor, dite_eq_left h], h.choose_spec.1, ?_⟩
  exact (used_iff A l j h.choose).mpr
    ⟨h.choose_spec.1.symm.le, below_trans h.choose_spec.2 ht⟩

omit [Fintype L] in
/-- The incidence matrix on full paths born at a binary vertex
splits into two laminar row families, including empty and repeated rows. -/
theorem binary_rows (v : Fin n) (A : Arms D L) (label : I → L)
    (hv : ∀ i, A.birth (label i) = v)
    (hdeg : (univ.filter fun e => D.src e = v).card ≤ 2) :
    TwoLaminar (path A ∘ label) := by
  obtain ⟨c, hc⟩ := two_colors _ hdeg
  refine ⟨branchColor D v c, ?_⟩
  intro e f h i he hf
  obtain ⟨j,hj⟩ := (mem_filter.mp he).2
  obtain ⟨k,hk⟩ := (mem_filter.mp hf).2
  obtain ⟨g,hg,hg',hg''⟩ := used_color A c v _ (hv i) j e hj
  obtain ⟨t,ht,ht',ht''⟩ := used_color A c v _ (hv i) k f hk
  have eq := hc g (mem_filter.mpr ⟨mem_univ _, hg'⟩) t
    (mem_filter.mpr ⟨mem_univ _, ht'⟩) (hg.symm.trans (h.trans ht))
  subst t
  have hdir : j = k := by
    cases j <;> cases k
    · rfl
    · exact False.elim ((disjoint_arms A _ g).elim hg'' ht'')
    · exact False.elim ((disjoint_arms A _ g).elim ht'' hg'')
    · rfl
  subst k
  have hu (a : I) : A.birth (label a) = A.birth (label i) := (hv a).trans (hv i).symm
  rcases le_total (D.src e) (D.src f) with hd|hd
  · right
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, earlier_cover A hj hk hd
      ((hu a).le.trans ((used_iff A _ _ _).mp hj).1) (mem_filter.mp ha).2⟩
  · left
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, earlier_cover A hk hj hd
      ((hu a).le.trans ((used_iff A _ _ _).mp hk).1) (mem_filter.mp ha).2⟩

omit [Fintype L] in
/-- Exact shared response on a binary apex, without additional
integrality assumptions or restrictions on the offers. -/
theorem binary_apex (v : Fin n) (A : Arms D L) (label : I → L)
    (hv : ∀ i, A.birth (label i) = v)
    (hdeg : (univ.filter fun e => D.src e = v).card ≤ 2)
    {y : I → ℝ} (hy : ∀ l, 0 ≤ y l) :
    ∃ F : Law (Finset I), (∀ l, F.prob (fun S => l ∈ S) ≤ y l) ∧
      ∀ e, min (load (path A ∘ label) y e) 1 ≤ F.prob (fun S => Hits (path A ∘ label) S e) :=
  commonApex _ (binary_rows v A label hv hdeg) (Signed.apex_integral v A label hv) hy

end WTAP.Local.Binary
end

#print axioms WTAP.Local.Binary.binary_apex

