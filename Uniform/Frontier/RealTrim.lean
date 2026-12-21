module

public import Uniform.Frontier.RealTrimBase

@[expose] public section


/-!
Lemma 2.2 and the stage counters in §2.1.
An edge takes the first unit in a common link order. A portion of
a link is indexed by the right endpoint of a half-open interval.
-/

noncomputable section

open Finset
open scoped Classical

namespace WTAP.Trim

variable {E L : Type} [Fintype L]

def mass (path : L → Finset E) (x : L → ℝ) (e : E) (l : L) : ℝ :=
  if e ∈ path l then x l else 0

def keep (path : L → Finset E) (k : L → ℕ) (x : L → ℝ) (e : E) : L → ℝ :=
  Orders.front k (mass path x e) 1

variable {path : L → Finset E} {k : L → ℕ} {x : L → ℝ}

theorem mass_nn (h : Cut path x) (e : E) (l : L) : 0 ≤ mass path x e l := by
  unfold mass
  split
  · exact h.1 l
  · exact le_rfl

theorem keep_nn (h : Cut path x) (k : L → ℕ) (e : E) (l : L) : 0 ≤ keep path k x e l :=
  Orders.front_nonneg (mass_nn h e) l

theorem keep_le (h : Cut path x) (k : L → ℕ) (e : E) (l : L) : keep path k x e l ≤ x l := by
  apply (Orders.front_le _ _ _ _).trans
  unfold mass
  split
  · exact le_rfl
  · exact h.1 l

theorem keep_total (h : Cut path x) (hk : Function.Injective k) (e : E) :
    ∑ l, keep path k x e l = 1 :=
  Orders.total_front hk (mass_nn h e) zero_le_one (h.2 e)

theorem covered_of_keep {e : E} {l : L} (hp : 0 < keep path k x e l) : e ∈ path l := by
  have hh : 0 < mass path x e l := hp.trans_le (Orders.front_le _ _ _ _)
  by_contra hn
  simp [mass, hn] at hh

/-- On the downward arm of l, an earlier link using f also uses its
predecessor e. This is the tree hypothesis needed for a suffix. -/
theorem keep_suffix (h : Cut path x) {l : L} {e f : E}
    (he : e ∈ path l) (hf : f ∈ path l)
    (earlier : ∀ j, k j < k l → f ∈ path j → e ∈ path j) :
    keep path k x e l ≤ keep path k x f l := by
  unfold keep Orders.front
  apply min_le_min
  · simp [mass, he, hf]
  apply max_le_max le_rfl
  apply sub_le_sub_left
  apply sum_le_sum
  intro j hj
  by_cases hu : f ∈ path j
  · simp [mass, hu, earlier j (mem_filter.mp hj).2 hu]
  · rw [show mass path x f j = 0 by simp [mass, hu]]
    exact mass_nn h e j

/-- If the retained prefix at i ends inside its interval, no later
interval on the same edge contributes a positive amount. -/
private theorem after_cut (h : Cut path x) {e : E} {i j : L} (hi : 0 < keep path k x e i)
    (hc : keep path k x e i < x i) (hij : k i < k j) : keep path k x e j ≤ 0 := by
  let A := fun l => univ.filter (fun m => k m < k l)
  have hc' : 1 - ∑ l ∈ A i, mass path x e l < mass path x e i := by
    have hm : mass path x e i = x i := ite_eq_left (covered_of_keep hi)
    unfold keep Orders.front at hc
    rw [← hm] at hc
    exact (le_max_right _ _).trans_lt ((min_lt_iff.mp hc).resolve_left (lt_irrefl _))
  have hs : insert i (A i) ⊆ A j := by
    intro m hm
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp hm with hm | hm
    · exact hm ▸ hij
    · exact lt_trans (mem_filter.mp hm).2 hij
  have ht := sum_le_sum_of_subset_of_nonneg (f := mass path x e) hs
    (fun m _ _ => mass_nn h e m)
  rw [sum_insert (show i ∉ A i by simp [A])] at ht
  have hn : 1 - ∑ l ∈ A j, mass path x e l ≤ 0 := by linarith
  exact (min_le_right _ _).trans (max_le le_rfl hn)

theorem one_cut (h : Cut path x) (hk : Function.Injective k) (e : E) :
    (univ.filter (fun l => 0 < keep path k x e l ∧ keep path k x e l < x l)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi', ci⟩ := (mem_filter.mp hi).2
  obtain ⟨hj', cj⟩ := (mem_filter.mp hj).2
  rcases lt_trichotomy (k i) (k j) with hh | hh | hh
  · exact False.elim (hj'.not_ge (after_cut h hi' ci hh))
  · exact hk hh
  · exact False.elim (hi'.not_ge (after_cut h hj' cj hh))

/-- The immediate predecessor of t, with zero used as the left boundary. -/
def start (S : Finset ℝ) (t : ℝ) : ℝ :=
  (insert 0 (S.filter fun s => s < t)).max' (insert_nonempty _ _)

def width (S : Finset ℝ) (t : ℝ) : ℝ := t - start S t

theorem start_nn (S : Finset ℝ) (t : ℝ) : 0 ≤ start S t :=
  le_max' _ _ (mem_insert_self _ _)

theorem start_lt (S : Finset ℝ) {t : ℝ} (ht : 0 < t) : start S t < t := by
  apply (max'_lt_iff _ _).mpr
  intro s hs
  rcases mem_insert.mp hs with h | h
  · exact h ▸ ht
  · exact (mem_filter.mp h).2

theorem le_start {S : Finset ℝ} {s t : ℝ} (h : s ∈ S) (hst : s < t) : s ≤ start S t :=
  le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨h, hst⟩))

/-- Telescoping over the intervals ending at or before a specified cut. -/
theorem sum_width (S : Finset ℝ) (hs : ∀ s ∈ S, 0 < s) {t : ℝ} (ht : t = 0 ∨ t ∈ S) :
    ∑ s ∈ S with s ≤ t, width S s = t := by
  suffices ∀ n : ℕ, ∀ b : ℝ, b = 0 ∨ b ∈ S → (S.filter (· ≤ b)).card ≤ n →
      ∑ s ∈ S with s ≤ b, width S s = b from this _ t ht le_rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b hb hn
    rcases hb with rfl | hb
    · have he : S.filter (· ≤ 0) = ∅ := by
        ext s
        simp only [mem_filter, notMem_empty, iff_false]
        intro h
        exact (hs s h.1).not_ge h.2
      rw [he, sum_empty]
    · have hp := start_lt S (hs b hb)
      have hd : start S b = 0 ∨ start S b ∈ S := by
        have h := mem_insert.mp ((insert 0 (S.filter fun s => s < b)).max'_mem (insert_nonempty _ _))
        exact h.imp_right (fun k => (mem_filter.mp k).1)
      have hmem : b ∈ S.filter (· ≤ b) := mem_filter.mpr ⟨hb, le_rfl⟩
      have he : (S.filter (· ≤ b)).erase b = S.filter (· ≤ start S b) := by
        ext s
        simp only [mem_erase, mem_filter]
        exact ⟨fun h => ⟨h.2.1, le_start h.2.1 (lt_of_le_of_ne h.2.2 h.1)⟩,
          fun h => ⟨(h.2.trans_lt hp).ne, h.1, (h.2.trans_lt hp).le⟩⟩
      have hl := (card_lt_card (erase_ssubset hmem)).trans_le hn
      rw [he] at hl
      rw [← add_sum_erase _ _ hmem, he, ih _ hl _ hd le_rfl, width, sub_add_cancel]

variable [Fintype E]

/-- Endpoints include the original right boundary and all strictly internal cuts.
Zero-length portions are discarded. -/
def ends (path : L → Finset E) (k : L → ℕ) (x : L → ℝ) (l : L) : Finset ℝ :=
  (insert (x l) ((univ.filter fun e => 0 < keep path k x e l ∧ keep path k x e l < x l).image
    (fun e => keep path k x e l))).filter (0 < ·)

abbrev Portion (path : L → Finset E) (k : L → ℕ) (x : L → ℝ) :=
  Σ l : L, ↥(ends path k x l)

def size (p : Portion path k x) : ℝ := width (ends path k x p.1) p.2.val

def retained (e : E) (p : Portion path k x) : Prop := p.2.val ≤ keep path k x e p.1

theorem ends_pos {l : L} {t : ℝ} (ht : t ∈ ends path k x l) : 0 < t :=
  (mem_filter.mp ht).2

theorem ends_le {l : L} {t : ℝ} (ht : t ∈ ends path k x l) : t ≤ x l := by
  rcases mem_insert.mp (mem_filter.mp ht).1 with h | h
  · exact h.le
  · obtain ⟨e, he, rfl⟩ := mem_image.mp h
    exact (mem_filter.mp he).2.2.le

theorem keep_boundary (h : Cut path x) (k : L → ℕ) (e : E) (l : L) :
    keep path k x e l = 0 ∨ keep path k x e l ∈ ends path k x l := by
  rcases (keep_nn h k e l).eq_or_lt with he | hp
  · exact .inl he.symm
  right
  apply mem_filter.mpr
  refine ⟨mem_insert.mpr ?_, hp⟩
  rcases (keep_le h k e l).eq_or_lt with he | hl
  · exact .inl he
  · exact .inr (mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hp, hl⟩, rfl⟩)

/-- Each link contributes one portion plus the number of distinct internal cuts.
Each edge is responsible for at most one such cut over the whole family. -/
theorem portion_bound (h : Cut path x) (hk : Function.Injective k) :
    Fintype.card (Portion path k x) ≤ Fintype.card L + Fintype.card E := by
  let P := fun l e => 0 < keep path k x e l ∧ keep path k x e l < x l
  have hc : ∀ l, (ends path k x l).card ≤ 1 + (univ.filter (P l)).card := by
    intro l
    unfold ends
    apply (card_filter_le _ _).trans
    apply (card_insert_le _ _).trans
    rw [add_comm 1]
    exact Nat.add_le_add_right card_image_le 1
  unfold Portion
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  apply (sum_le_sum (s := univ) (fun l _ => hc l)).trans
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_univ]
  apply Nat.add_le_add_left
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : E, (1 : ℕ) := by
      apply sum_le_sum
      intro e _
      have h' := one_cut h hk e
      rw [card_filter] at h'
      exact h'
    _ = _ := by simp

theorem size_pos (p : Portion path k x) : 0 < size p :=
  sub_pos.mpr (start_lt _ (ends_pos p.2.property))

theorem size_total (h : Cut path x) (k : L → ℕ) (l : L) :
    ∑ t : ↥(ends path k x l), size (path := path) (k := k) (x := x) ⟨l, t⟩ = x l := by
  have hu : x l = 0 ∨ x l ∈ ends path k x l := by
    rcases (h.1 l).eq_or_lt with he | hp
    · exact .inl he.symm
    · exact .inr (mem_filter.mpr ⟨mem_insert_self _ _, hp⟩)
  have he := sum_width _ (fun _ ht => ends_pos ht) hu
  rw [filter_eq_self.mpr (fun _ ht => ends_le ht)] at he
  exact (sum_coe_sort (ends path k x l) (width (ends path k x l))).trans he

/-- All points of one half-open portion have the same retention decision.
Boundary points are assigned to the interval on their right. -/
theorem retained_iff (h : Cut path x) (e : E) (p : Portion path k x) (s : ℝ)
    (hs : start (ends path k x p.1) p.2.val ≤ s) (ht : s < p.2.val) :
    retained e p ↔ s < keep path k x e p.1 := by
  constructor
  · exact fun he => ht.trans_le he
  · intro hl
    by_contra hn
    have hu : keep path k x e p.1 < p.2.val := lt_of_not_ge hn
    rcases keep_boundary h k e p.1 with he | he
    · rw [he] at hl
      exact hl.not_ge ((start_nn _ _).trans hs)
    · exact hl.not_ge ((le_start he hu).trans hs)

theorem retained_on_path (p : Portion path k x) {e : E} (hp : retained e p) : e ∈ path p.1 :=
  covered_of_keep ((ends_pos p.2.property).trans_le hp)

theorem portion_suffix (h : Cut path x) (p : Portion path k x) {e f : E}
    (hf : f ∈ path p.1) (earlier : ∀ j, k j < k p.1 → f ∈ path j → e ∈ path j)
    (hp : retained e p) : retained f p :=
  LE.le.trans hp (keep_suffix h (retained_on_path p hp) hf earlier)

def onEdge (e : E) (p : Portion path k x) : ℝ := if retained e p then size p else 0

theorem onEdge_nonneg (e : E) (p : Portion path k x) : 0 ≤ onEdge e p := by
  unfold onEdge
  split
  · exact (size_pos p).le
  · exact le_rfl

theorem onEdge_link (h : Cut path x) (k : L → ℕ) (e : E) (l : L) :
    (∑ t : ↥(ends path k x l), onEdge (path := path) (k := k) (x := x) e ⟨l, t⟩) =
      keep path k x e l := by
  have he := sum_width _ (fun _ ht => ends_pos ht) (keep_boundary h k e l)
  rw [sum_filter] at he
  rw [← he] -- only the right side depends on the cut as a syntactic expression
  refine Eq.trans ?_ (sum_coe_sort (ends path k x l)
    (fun t => if t ≤ keep path k x e l then width (ends path k x l) t else 0))
  apply sum_congr rfl
  intro t _
  by_cases ht : t.val ≤ keep path k x e l
  · simp [onEdge, retained, size, ht]
  · simp [onEdge, retained, ht]

theorem onEdge_unit (h : Cut path x) (hk : Function.Injective k) (e : E) :
    (∑ p : Portion path k x, onEdge e p) = 1 := by
  rw [Fintype.sum_sigma]
  exact (sum_congr rfl (fun l _ => onEdge_link h k e l)).trans (keep_total h hk e)

section Counters

variable {I : Type} [Fintype I]

/-- Mass strictly before, and precisely at, the indexed stage. -/
def beforeMass (w : I → ℝ) (time : I → ℕ) (i : ℕ) : ℝ :=
  ∑ p, if time p < i then w p else 0

def atMass (w : I → ℝ) (time : I → ℕ) (i : ℕ) : ℝ :=
  ∑ p, if time p = i then w p else 0

theorem before_succ (w : I → ℝ) (time : I → ℕ) (i : ℕ) :
    beforeMass w time (i + 1) = beforeMass w time i + atMass w time i := by
  unfold beforeMass atMass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  split_ifs <;> first | omega | simp

theorem before_final {w : I → ℝ} (hw : ∀ p, 0 ≤ w p) (hunit : ∑ p, w p = 1)
    (time : I → ℕ) {n : ℕ} (ht : ∀ p, 0 < w p → time p < n) :
    beforeMass w time n = 1 := by
  apply Eq.trans _ hunit
  apply sum_congr rfl
  intro p _
  by_cases hp : 0 < w p
  · exact ite_eq_left (ht p hp)
  · simp [(hw p).antisymm (le_of_not_gt hp) |>.symm]

/-- Stage counts for any ordered unit of nonnegative weights. Zero
weights need no meaningful times. -/
def fromMass {n : ℕ} (w : I → ℝ) (birth act : I → ℕ)
    (hw : ∀ p, 0 ≤ w p) (hunit : ∑ p, w p = 1)
    (ht : ∀ p, 0 < w p → birth p ≤ act p ∧ act p < n) : Counts n where
  r := beforeMass w birth
  q := beforeMass w act
  a := atMass w birth
  d := atMass w act
  r0 := by simp [beforeMass]
  q0 := by simp [beforeMass]
  r1 := before_final hw hunit birth (fun p hp => (ht p hp).1.trans_lt (ht p hp).2)
  q1 := before_final hw hunit act (fun p hp => (ht p hp).2)
  birth := fun i _ => before_succ w birth i
  activation := fun i _ => before_succ w act i
  an := fun _ _ => sum_nonneg (fun p _ => by split; exact hw p; exact le_rfl)
  qn := fun _ _ => sum_nonneg (fun p _ => by split; exact hw p; exact le_rfl)
  qr := by
    intro i _
    apply sum_le_sum
    intro p _
    by_cases hp : 0 < w p
    · split_ifs with ha hb
      · exact le_rfl
      · exact False.elim (hb ((ht p hp).1.trans_lt ha))
      · exact hw p
      · exact le_rfl
    · simp [((hw p).antisymm (le_of_not_gt hp)).symm]
  cap := by
    intro i _
    rw [← before_succ]
    apply le_trans _ hunit.le
    apply sum_le_sum
    intro p _
    split
    · exact le_rfl
    · exact hw p

end Counters

/-- Among retained predecessors of e on the same arm, take the earliest
upper endpoint. The fallback value is used only for irrelevant portions. -/
def actTime (above : E → E → Prop) (time : E → ℕ) (e : E)
    (p : Portion path k x) : ℕ :=
  let S := univ.filter (fun f => above f e ∧ retained f p)
  if hn : S.Nonempty then (S.image time).min' (hn.image time) else 0

theorem act_witness {above : E → E → Prop} (href : ∀ e, above e e)
    (time : E → ℕ) {e : E} {p : Portion path k x} (hp : retained e p) :
    ∃ f, above f e ∧ retained f p ∧ actTime above time e p = time f ∧ time f ≤ time e := by
  let S := univ.filter (fun f => above f e ∧ retained f p)
  have he : e ∈ S := mem_filter.mpr ⟨mem_univ _, href e, hp⟩
  have hn : S.Nonempty := ⟨e, he⟩
  have ht : actTime above time e p = (S.image time).min' (hn.image time) :=
    dite_eq_left hn
  obtain ⟨f, hf, heq⟩ := mem_image.mp ((S.image time).min'_mem (hn.image time))
  exact ⟨f, (mem_filter.mp hf).2.1, (mem_filter.mp hf).2.2, ht.trans heq.symm,
    heq.le.trans (min'_le _ _ (mem_image_of_mem time he))⟩

/-- Concrete stage counters for the unit retained on e. -/
def counters {n : ℕ} (h : Cut path x) (hk : Function.Injective k)
    (birth : L → ℕ) (time : E → ℕ) (above : E → E → Prop) (href : ∀ e, above e e)
    (hb : ∀ l, ∀ e ∈ path l, birth l ≤ time e) (ht : ∀ e, time e < n)
    (e : E) : Counts n :=
  fromMass (fun p : Portion path k x => onEdge e p) (fun p => birth p.1)
    (actTime above time e) (onEdge_nonneg e) (onEdge_unit h hk e) (by
      intro p hp
      have hh : retained e p := by
        by_contra hn
        simp [onEdge, hn] at hp
      obtain ⟨f, _, hf, heq, _⟩ := act_witness href time hh
      rw [heq]
      exact ⟨hb p.1 f (retained_on_path p hf), ht f⟩)

/-- Summing over the entire portion type, restricted to one original link,
recovers that link's mass even if its interval is empty. -/
theorem sum_parent [DecidableEq L] (h : Cut path x) (k : L → ℕ) (l : L) :
    (∑ p : Portion path k x, if p.1 = l then size p else 0) = x l := by
  rw [Fintype.sum_sigma,sum_eq_single l]
  · simpa only [ite_true] using size_total h k l
  · intro j _ hj
    simp [hj]
  · simp

#print axioms portion_bound
#print axioms sum_parent
#print axioms onEdge_unit
#print axioms counters
end WTAP.Trim
