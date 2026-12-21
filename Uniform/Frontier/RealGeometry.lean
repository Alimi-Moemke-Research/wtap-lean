module

public import Uniform.Frontier.RealGeometryCore
public import Uniform.Frontier.RealPricesCore

@[expose] public section


/-!
Directed arm geometry and edge counters from WTAP.Geometry. Incidence
on each arm is binary, and a retained suffix has no unpaid outgoing
flow after its first active source.
-/
noncomputable section

open Finset
open scoped Classical

namespace WTAP.Geometry

open Price

variable {n : ℕ} {E L : Type} [Fintype E] [Fintype L]
    {D : Tree (Fin n) E} (A : Arms D L)
    {k : L → ℕ} {x : L → ℝ}

theorem birth_le (p : Piece A k x) (j : Bool) : A.birth p.1 ≤ activation A p j := by
  unfold activation
  split
  next hn =>
    obtain ⟨e, he, heq⟩ := mem_image.mp (((saved A p j).image D.src).min'_mem (hn.image D.src))
    rw [← heq]
    exact (arm_reachable (A.path _ _) (A.w_nonneg _ _) (mem_filter.mp he).2.1).le
  next => exact le_rfl

theorem birth_le_time (e : E) (p : Piece A k x) : A.birth p.1 ≤ time A e p := by
  unfold time
  split <;> exact birth_le _ _ _

def counts (h : Cut (path A) x) (hk : Function.Injective k) (e : E) : Counts n :=
  Trim.fromMass (fun p : Piece A k x => Trim.onEdge e p)
    (fun p => (A.birth p.1).val) (fun p => (time A e p).val) (Trim.onEdge_nonneg e)
    (Trim.onEdge_unit h hk e) (fun p _ => ⟨birth_le_time A e p, (time A e p).isLt⟩)

theorem birth_before_active (p : Piece A k x) (j : Bool) (e : E) (v : Fin n)
    (h : (arms A k x).active p j e v ≠ 0) : (arms A k x).birth p ≤ v := by
  change A.birth p.1 ≤ v
  by_cases hv : activation A p j = v
  · exact (birth_le A p j).trans_eq hv
  · simp [arms, hv] at h

omit [Fintype E] in
theorem first_edge {a c : Fin n} (ha : Below D a c) (hne : a ≠ c) :
    ∃ e, D.src e = a ∧ Below D (D.dst e) c := by
  induction ha with
  | self => exact False.elim (hne rfl)
  | down e h ih =>
    by_cases he : D.src e = a
    · exact ⟨e, he, Below.self⟩
    obtain ⟨i, hi, hh⟩ := ih (Ne.symm he)
    exact ⟨i, hi, Below.down e hh⟩

def cutSign (D : Tree (Fin n) E) (e : E) (a : Fin n) : ℝ :=
  if Below D (D.dst e) a then -1 else 0

omit [Fintype E] in
private theorem delta_sign (e f : E) :
    cutSign D e (D.src f) - cutSign D e (D.dst f) = if e = f then 1 else 0 := by
  by_cases h : e = f
  · subst f
    have hu : ¬ Below D (D.dst e) (D.src e) := fun h => (D.down e).not_ge h.le
    simp [cutSign, hu, Below.self]
  have hi : Below D (D.dst e) (D.dst f) ↔ Below D (D.dst e) (D.src f) :=
    ⟨fun hh => hh.up (fun h' => h (D.single h'.symm)) rfl, Below.down f⟩
  simp [cutSign, hi, h]

section
omit [Fintype L]
/-- Unit arm flows on a directed tree are binary, by telescoping
the indicator of the component below the edge. -/
theorem incidence (l : L) (j : Bool) (e : E) :
    A.w l j e = cutSign D e (A.birth l) - cutSign D e (A.tip l j) := by
  have hh := along_arm D (A.path l j) (cutSign D e)
  simpa only [delta_sign, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true] using hh

theorem used_iff (l : L) (j : Bool) (e : E) :
    A.w l j e ≠ 0 ↔ A.birth l ≤ D.src e ∧ Below D (D.dst e) (A.tip l j) := by
  have hx : ∀ h : A.birth l ≤ D.src e, ¬ Below D (D.dst e) (A.birth l) :=
    fun h hh => (D.down e).not_ge (hh.le.trans h)
  constructor
  · intro hn
    have h := (arm_reachable (A.path _ _) (A.w_nonneg _ _) hn).le
    refine ⟨h, ?_⟩
    by_contra ht
    simp [incidence A l j e, cutSign, hx h, ht] at hn
  · rintro ⟨h, ht⟩
    simp [incidence A l j e, cutSign, hx h, ht]

theorem used_one {l : L} {j : Bool} {e : E} (h : A.w l j e ≠ 0) : A.w l j e = 1 := by
  obtain ⟨hs, ht⟩ := (used_iff A l j e).mp h
  have hn : ¬ Below D (D.dst e) (A.birth l) :=
    fun hh => (D.down e).not_ge (hh.le.trans hs)
  simp [incidence A l j e, cutSign, hn, ht]

theorem disjoint_arms (l : L) (e : E) : A.w l false e = 0 ∨ A.w l true e = 0 := by
  by_contra! h
  have hreach := Below.down e (arm_reachable (A.path _ _) (A.w_nonneg _ _) h.1)
  have ht := ((used_iff A l false e).mp h.1).1.trans_lt (D.down e)
  obtain ⟨i, hi, hi'⟩ := first_edge hreach ht.ne
  have hboth : ∀ j, A.w l j i ≠ 0 := by
    intro j
    apply (used_iff A l j i).mpr
    refine ⟨hi.symm.le, below_trans hi' ((used_iff A l j e).mp ?_).2⟩
    cases j
    · exact h.1
    · exact h.2
  exact (A.separate l i hi).elim (hboth false) (hboth true)

/-- The order on sources is the path order on any fixed downward arm. -/
theorem order_arm {l : L} {j : Bool} {e f : E}
    (he : A.w l j e ≠ 0) (hf : A.w l j f ≠ 0) (h : D.src e ≤ D.src f) :
    Below D (D.dst e) (D.dst f) := by
  have he' := ((used_iff A l j e).mp he).2
  have hf' := ((used_iff A l j f).mp hf).2
  rcases le_or_gt (D.dst e) (D.dst f) with hd | hd
  · exact common_desc he' hf' hd
  · have hh := (common_desc hf' he' hd.le).up hd.ne' (e := e) rfl
    exact False.elim ((D.down f).not_ge (hh.le.trans h))

theorem earlier_cover {l i : L} {j : Bool} {e f : E}
    (he : A.w l j e ≠ 0) (hf : A.w l j f ≠ 0) (h : D.src e ≤ D.src f)
    (hi : A.birth i ≤ D.src e) (hif : f ∈ path A i) : e ∈ path A i := by
  obtain ⟨j', hj⟩ := (mem_filter.mp hif).2
  exact mem_filter.mpr ⟨mem_univ _, j', (used_iff A i j' e).mpr
    ⟨hi, below_trans (order_arm A he hf h) ((used_iff A i j' f).mp hj).2⟩⟩

end

theorem nested {seg : Finset E} (v : Fin n) (l : L) (j : Bool)
    (hseg : ∀ e ∈ seg, A.w l j e ≠ 0 ∧ v ≤ D.src e) :
    WTAP.Nested (path A) (Finset.univ.filter fun i => A.birth i ≤ v) seg := by
  intro e he f hf
  obtain ⟨hew, hev⟩ := hseg e he
  obtain ⟨hfw, hfv⟩ := hseg f hf
  rcases le_total (D.src e) (D.src f) with h | h
  · exact .inr (fun i hi => earlier_cover A hew hfw h ((mem_filter.mp hi).2.trans hev))
  · exact .inl (fun i hi => earlier_cover A hfw hew h ((mem_filter.mp hi).2.trans hfv))

theorem suffix_arm (h : Cut (path A) x) (hk : Ordered A k)
    (p : Piece A k x) (j : Bool) {e f : E} (he : e ∈ saved A p j)
    (hf : A.w p.1 j f ≠ 0) (ho : D.src e ≤ D.src f) : f ∈ saved A p j := by
  obtain ⟨hew, her⟩ := (mem_filter.mp he).2
  refine mem_filter.mpr ⟨mem_univ _, hf, ?_⟩
  refine Trim.portion_suffix h p (mem_filter.mpr ⟨mem_univ _, j, hf⟩) ?_ her
  intro i hi
  exact earlier_cover A hew hf ho ((hk i p.1 hi).trans ((used_iff A _ _ _).mp hew).1)

theorem activation_le {p : Piece A k x} {j : Bool} {e : E}
    (he : e ∈ saved A p j) : activation A p j ≤ D.src e := by
  have hn : (saved A p j).Nonempty := ⟨e, he⟩
  rw [activation, dite_eq_left hn]
  exact min'_le _ _ (mem_image_of_mem _ he)

theorem first_saved {p : Piece A k x} {j : Bool} (hn : (saved A p j).Nonempty) :
    ∃ e ∈ saved A p j, D.src e = activation A p j := by
  rw [activation, dite_eq_left hn]
  exact mem_image.mp (((saved A p j).image D.src).min'_mem (hn.image D.src))

theorem active_iff (p : Piece A k x) (j : Bool) (e : E) (v : Fin n) :
    (arms A k x).active p j e v ≠ 0 ↔ e ∈ saved A p j ∧ activation A p j = v := by
  by_cases hr : Trim.retained e p <;> by_cases ht : activation A p j = v <;>
    simp [arms, saved, hr, ht]

theorem active_one {p : Piece A k x} {j : Bool} {e : E} {v : Fin n}
    (hh : (arms A k x).active p j e v ≠ 0) : (arms A k x).active p j e v = 1 := by
  obtain ⟨hs, he⟩ := (active_iff A p j e v).mp hh
  obtain ⟨hw, hr⟩ := (mem_filter.mp hs).2
  simp [arms, hr, he, used_one A hw]

omit [Fintype E] in
private theorem predecessor (g : E) {u : Fin n} (hg : Below D (D.dst g) u) :
    ∃ i, D.dst i = u ∧ D.src g ≤ D.src i := by
  cases hg with
  | self => exact ⟨g, rfl, le_rfl⟩
  | down i h => exact ⟨i, rfl, (D.down g).le.trans h.le⟩

/-- At every other vertex a nonzero outgoing activation has a paid
incoming edge, since the path from the activation down to that vertex
is retained throughout. -/
theorem retained (h : Cut (path A) x) (hk : Ordered A k) : Price.Retained (arms A k x) := by
  intro p j t u hne
  let f := fun e => (arms A k x).active p j e t
  change flow D.src f u ≤ flow D.dst f u
  by_cases hout : ∃ e, D.src e = u ∧ f e ≠ 0
  · obtain ⟨e, he, he'⟩ := hout
    obtain ⟨hs, ht⟩ := (active_iff A p j e t).mp he'
    obtain ⟨g, hg, hg'⟩ := first_saved A (show (saved A p j).Nonempty from ⟨e, hs⟩)
    have htu : t < u := lt_of_le_of_ne (ht.symm.le.trans ((activation_le A hs).trans_eq he))
      (Ne.symm hne)
    have hbu := (birth_le A p j).trans_lt (ht.le.trans_lt htu)
    have hflow : flow D.src (A.w p.1 j) u ≤ flow D.dst (A.w p.1 j) u := by
      have hh := A.path p.1 j u
      rw [ite_eq_right hbu.ne] at hh
      split at hh <;> linarith
    have hge : D.src g < D.src e := by rw [he, hg', ht]; exact htu
    have hw := (mem_filter.mp hs).2.1
    have hreach := order_arm A (mem_filter.mp hg).2.1 hw hge.le
    have hde : D.dst e ≠ D.dst g := fun eq => hge.ne (congrArg D.src (D.single eq).symm)
    have hu : Below D (D.dst g) u := he ▸ hreach.up hde (e := e) rfl
    obtain ⟨i, hi, hgi⟩ := predecessor g hu
    have hki : A.w p.1 j i ≠ 0 := by
      apply (used_iff A _ _ _).mpr
      refine ⟨(birth_le A p j).trans (hg' ▸ hgi), ?_⟩
      rw [hi, ← he]
      exact below_trans (Below.down e Below.self) ((used_iff A _ _ _).mp hw).2
    have hsi := suffix_arm A h hk p j hg hki hgi
    have hfi : f i = A.w p.1 j i := by
      simp [f, arms, ht, (mem_filter.mp hsi).2.2]
    have hsub : ∀ a, f a ≤ A.w p.1 j a := by
      intro a
      unfold f
      simp only [arms]
      split_ifs <;> first | exact le_rfl | exact A.w_nonneg _ _ _
    apply (flow_mono D.src hsub u).trans
    apply hflow.trans
    rw [entering _ _ hi, entering _ _ hi, hfi]
  · have hzero : flow D.src f u = 0 := by
      apply sum_eq_zero
      intro e _
      by_cases he : D.src e = u
      · rw [ite_eq_left he]
        exact Classical.byContradiction (fun he' => hout ⟨e, he, he'⟩)
      · exact ite_eq_right he
    rw [hzero]
    exact flow_nonneg D.dst f (fun e => (arms A k x).nonneg p j e t) u

omit [Fintype L] in
theorem arm_sum {l : L} {e : E} (he : e ∈ path A l) :
    A.w l false e + A.w l true e = 1 := by
  obtain ⟨j, hj⟩ := (mem_filter.mp he).2
  rcases disjoint_arms A l e with h | h
  · cases j
    · exact False.elim (hj h)
    · rw [h, used_one A hj, zero_add]
  · cases j
    · rw [h, used_one A hj, add_zero]
    · exact False.elim (hj h)

theorem active_sum (p : Piece A k x) (e : E) (v : Fin n) :
    Trim.size p * ((arms A k x).M p (Price.keep false) e v +
      (arms A k x).M p (Price.keep true) e v) =
      if time A e p = v then Trim.onEdge e p else 0 := by
  by_cases hr : Trim.retained e p
  · have hh := arm_sum A (Trim.retained_on_path p hr)
    by_cases hw : A.w p.1 false e = 0
    · have h' : A.w p.1 true e = 1 := by rw [hw, zero_add] at hh; exact hh
      simp [Arms.M, Price.keep, arms, Trim.onEdge, time, hw, h', hr, mul_ite]
    · have h' : A.w p.1 true e = 0 := (disjoint_arms A p.1 e).resolve_left hw
      simp [Arms.M, Price.keep, arms, Trim.onEdge, time, h', hr, used_one A hw, mul_ite]
  · simp [Arms.M, Price.keep, arms, Trim.onEdge, hr]

theorem d_eq (h : Cut (path A) x) (hk : Function.Injective k) (e : E) (v : Fin n) :
    (counts A h hk e).d v.val = Price.mass (arms A k x) Trim.size Price.keep e v := by
  change (∑ p : Piece A k x, if (time A e p).val = v.val then Trim.onEdge e p else 0) = _
  unfold Price.mass
  apply sum_congr rfl
  intro p _
  simp only [active_sum A p e v, Fin.val_inj]

theorem a_le (h : Cut (path A) x) (hk : Function.Injective k) (e : E) (v : Fin n) :
    (counts A h hk e).a v.val ≤ Price.mass (arms A k x) Trim.size Price.full e v := by
  change (∑ p : Piece A k x, if (A.birth p.1).val = v.val then Trim.onEdge e p else 0) ≤ _
  unfold Price.mass
  apply sum_le_sum
  intro p _
  simp only [Fin.val_inj]
  by_cases hr : Trim.retained e p
  · have hh := arm_sum A (Trim.retained_on_path p hr)
    by_cases hb : A.birth p.1 = v
    · simp [Arms.M, Price.full, arms, Trim.onEdge, hr, hb, hh]
    · simp [Arms.M, Price.full, arms, hb]
  · rw [Trim.onEdge, ite_eq_right hr, ite_self]
    exact mul_nonneg (Trim.size_pos p).le (add_nonneg
      ((arms A k x).M_nonneg p _ e v) ((arms A k x).M_nonneg p _ e v))

theorem unit (h : Cut (path A) x) (hk : Function.Injective k) (e : E) :
    ∑ t, Price.mass (arms A k x) Trim.size Price.keep e t = 1 := by
  rw [← (counts A h hk e).q1, prefix_q _ _ le_rfl, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl (fun v _ => (d_eq A h hk e v).symm)

#print axioms nested
#print axioms retained
#print axioms d_eq
#print axioms a_le
#print axioms unit
end WTAP.Geometry
end
