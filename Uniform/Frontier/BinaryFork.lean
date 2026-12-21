module

public import Uniform.Frontier.BinaryEnvelope
public import Uniform.Frontier.RealSchedules
public import Uniform.Frontier.RealGeometry

@[expose] public section


/-! # Scalar certificates on binary forks

Select the envelopes and bonuses at the outgoing edges of each vertex.
Each selection is propagated to every edge in its branch. Its domain
contains all subsequent old activation masses there, by flow conservation.
Off the branches use a side with domain one, since the common clock can
still record positive mass on an unrelated edge.
-/
noncomputable section
namespace WTAP.BinaryEnvelope
open Finset
open scoped Classical
open WTAP.Price (Tree Arms Bonus Aligned Retained flow oldMass old_nonneg
  old_along old_eq_counts entering_unit Below)
open WTAP.Geometry

namespace Sliced
/-! The old activation mass can index a monotone family of potentials.
Only continuity along a fixed slice is needed. -/

variable {g μ k : ℝ} {Y : ℝ → ℝ → ℝ}

/-- The one-point test for all states on a single branch. -/
def Diagonal (s : Side g) (P : ℝ → ℝ) (Y : ℝ → ℝ → ℝ) (μ m : ℝ) : Prop :=
  ∀ q r a : ℝ, 0 ≤ q → q ≤ m → q ≤ r → 0 < a → r + a ≤ 1 →
    drop (fun z => Y z q) μ (P q) r a ≤ a * s.W (max (Y r q - μ*q) 0)

/-- The only numerical hypotheses. A side with mass zero is allowed. -/
structure Certificate (g μ k : ℝ) (Y : ℝ → ℝ → ℝ) : Prop where
  hg : 0 ≤ g
  hμ : 0 ≤ μ
  hk : 0 ≤ k
  cont : ∀ q ∈ Set.Icc (0:ℝ) 1, ContinuousOn (fun r => Y r q) (Set.Icc q 1)
  upper : ∀ q ∈ Set.Icc (0:ℝ) 1, ∀ r ∈ Set.Icc q 1, Y r q ≤ 1
  mono : ∀ r ∈ Set.Icc (0:ℝ) 1, MonotoneOn (Y r) (Set.Icc 0 r)
  start : Y 0 0 = 1
  finish : Y 1 1 ≤ μ-k
  fork : ∀ m n : ℝ, 0 ≤ m → 0 ≤ n → m+n ≤ 1 →
    ∃ s t : Side g, ∃ P Q : ℝ → ℝ, Bonus P m ∧ Bonus Q n ∧ P m + Q n ≤ k ∧
      Compatible s t ∧ Diagonal s P Y μ m ∧ Diagonal t Q Y μ n

variable {n : ℕ} {E L : Type} [Fintype E] {D : Tree (Fin n) E}

/-- The same selection supplies the schedule and the two-arm quotas. -/
structure Rows (A : Arms D L) (c : E → Counts n) (μ k : ℝ) (Y : ℝ → ℝ → ℝ)
    (s : E → ℕ → Side g) (P : E → ℕ → ℝ → ℝ) : Prop where
  hf : ∀ e (v : Fin n), Bonus (P e v.val) ((c e).q v.val)
  hbranch : ∀ (v : Fin n) i e, D.src e = D.dst i → D.dst i ≠ v → P e v.val = P i v.val
  hbud : ∀ v : Fin n, flow D.src (fun e => P e v.val ((c e).q v.val)) v ≤ k
  test : ∀ e (v : Fin n), Test (s e v.val) ((c e).a v.val)
    (Y ((c e).r v.val) ((c e).q v.val) - μ*(c e).q v.val)
    (drop (fun z => Y z ((c e).q v.val)) μ (P e v.val ((c e).q v.val)) ((c e).r v.val) ((c e).a v.val))
  hcomp : ∀ (v : Fin n) l, A.birth l = v → ∀ e f, A.w l false e ≠ 0 → A.w l true f ≠ 0 →
    Compatible (s e v.val) (s f v.val)

private structure Row (g : ℝ) where
  side : Side g
  P : ℝ → ℝ
  m : ℝ

private def Row.valid (r : Row g) (Y : ℝ → ℝ → ℝ) (μ : ℝ) : Prop :=
  Bonus r.P r.m ∧ Diagonal r.side r.P Y μ r.m

omit [Fintype E] in
private theorem select (H : Certificate g μ k Y) (S : Finset E) (hS : S.card ≤ 2)
    (m : E → ℝ) (hn : ∀ i, 0 ≤ m i) (hm : ∑ i ∈ S, m i ≤ 1) :
    ∃ r : E → Row g,
      (∀ i ∈ S, (r i).m = m i ∧ (r i).valid Y μ) ∧
      (∑ i ∈ S, (r i).P (m i)) ≤ k ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Compatible (r i).side (r j).side := by
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with hz | ho | ht
  · obtain ⟨s, _, P, _, _⟩ := H.fork 0 0 le_rfl le_rfl (by norm_num)
    rw [card_eq_zero.mp hz]
    exact ⟨fun _ => ⟨s,P,0⟩, by simp [H.hk]⟩
  · obtain ⟨i, rfl⟩ := card_eq_one.mp ho
    obtain ⟨s, _, P, Q, hP,hQ,hb,_,hD,_⟩ := H.fork (m i) 0 (hn i) le_rfl (by simpa using hm)
    rw [hQ.zero,add_zero] at hb
    refine ⟨fun _ => ⟨s,P,m i⟩, ?_, ?_, ?_⟩
    · simpa only [mem_singleton, forall_eq] using
        (show m i = m i ∧ (Row.mk s P (m i)).valid Y μ from ⟨rfl,hP,hD⟩)
    · simpa using hb
    · simp
  · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp ht
    obtain ⟨s,t,P,Q,hP,hQ,hb,hst,hD,hE⟩ := H.fork (m i) (m j) (hn i) (hn j)
      (by simpa [hij] using hm)
    let r : E → Row g := fun e => if e = i then ⟨s,P,m i⟩ else ⟨t,Q,m j⟩
    have hi : r i = ⟨s,P,m i⟩ := ite_eq_left rfl
    have hj : r j = ⟨t,Q,m j⟩ := ite_eq_right hij.symm
    refine ⟨r,?_,?_,?_⟩
    · intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · rw [hi]
        exact ⟨rfl,hP,hD⟩
      · rw [hj]
        exact ⟨rfl,hQ,hE⟩
    · simpa [hij,hi,hj] using hb
    · intro e he f hf hne
      simp only [mem_insert, mem_singleton] at he hf
      rcases he with rfl | rfl <;> rcases hf with rfl | rfl
      · exact False.elim (hne rfl)
      · rw [hi,hj]
        exact hst
      · rw [hi,hj]
        exact hst.symm
      · exact False.elim (hne rfl)

section Region

private def Top (D : Tree (Fin n) E) (v : Fin n) (i e : E) : Prop :=
  D.src i = v ∧ Below D (D.dst i) (D.dst e)

omit [Fintype E] in
private theorem Top.unique {v : Fin n} {i j e : E} (hi : Top D v i e) (hj : Top D v j e) :
    i = j := by
  rcases lt_trichotomy (D.dst i) (D.dst j) with h | h | h
  · have hb := (common_desc hi.2 hj.2 h.le).up h.ne' (e := j) rfl
    exact False.elim ((D.down i).not_ge (hb.le.trans_eq (hj.1.trans hi.1.symm)))
  · exact D.single h
  · have hb := (common_desc hj.2 hi.2 h.le).up h.ne' (e := i) rfl
    exact False.elim ((D.down j).not_ge (hb.le.trans_eq (hi.1.trans hj.1.symm)))

private def propagate (D : Tree (Fin n) E) (v : Fin n) (r : E → Row g) (f : Row g) (e : E) :=
  if h : ∃ i, Top D v i e then r h.choose else f

variable {v : Fin n} {i e : E}

private theorem from_top (r : E → Row g) (f : Row g) (h : Top D v i e) :
    propagate D v r f e = r i := by
  have he : ∃ j, Top D v j e := ⟨i,h⟩
  rw [propagate, dite_eq_left he, he.choose_spec.unique h]

private theorem propagate_branch (r : E → Row g) (f : Row g)
    (hi : D.src e = D.dst i) (hne : D.dst i ≠ v) :
    propagate D v r f e = propagate D v r f i := by
  have hu (j : E) (h : Top D v j e) : Top D v j i := by
    have hh : D.dst e ≠ D.dst j := fun h' => hne (hi.symm.trans ((congrArg D.src
      (D.single h')).trans h.1))
    exact ⟨h.1, hi ▸ h.2.up hh (e := e) rfl⟩
  by_cases h : ∃ j, Top D v j i
  · obtain ⟨j,hj⟩ := h
    have he : Top D v j e := ⟨hj.1,Below.down e (hi.symm ▸ hj.2)⟩
    rw [from_top r f he,from_top r f hj]
  · have hn : ¬∃ j, Top D v j e := fun ⟨j,hj⟩ => h ⟨j,hu j hj⟩
    rw [propagate, propagate, dite_eq_right h, dite_eq_right hn]

omit [Fintype E] in
private theorem no_top (h : ¬Below D v (D.src e)) : ¬∃ i, Top D v i e := by
  rintro ⟨i,hi⟩
  apply h
  have hb : Below D v (D.src i) := hi.1.symm ▸ Below.self
  have hu := below_trans (Below.down i hb) hi.2
  exact hu.up ((hb.le.trans_lt (D.down i)).trans_le hi.2.le).ne' rfl

end Region

private theorem top_used (A : Arms D L) (l : L) (j : Bool) (e : E) (he : A.w l j e ≠ 0) :
    ∃ i, Top D (A.birth l) i e ∧ A.w l j i ≠ 0 := by
  have hb := Price.arm_reachable (A.path _ _) (A.w_nonneg _ _) he
  obtain ⟨i,hi,hu⟩ := first_edge (Below.down e hb) (hb.le.trans_lt (D.down e)).ne
  exact ⟨i,⟨hi,hu⟩,(used_iff A l j i).mpr
    ⟨hi.symm.le,below_trans hu ((used_iff A l j e).mp he).2⟩⟩

private theorem test_of_valid (H : Certificate g μ k Y) (r : Row g) (hr : r.valid Y μ)
    (c : Counts n) (v : Fin n) (h : c.q v.val ≤ r.m) :
    Test r.side (c.a v.val) (Y (c.r v.val) (c.q v.val) - μ*c.q v.val)
      (drop (fun z => Y z (c.q v.val)) μ (r.P (c.q v.val)) (c.r v.val) (c.a v.val)) := by
  have hq := c.qn _ v.isLt
  have hp := hr.1.nonneg _ hq h
  rcases (c.an _ v.isLt).eq_or_lt with hz | ha
  · rw [← hz]
    intro t _
    simpa only [drop,add_zero,sub_self,mul_zero,zero_mul,zero_add,min_eq_left hp] using
      (le_max_right (Y (c.r v.val) (c.q v.val) - μ*c.q v.val - t) 0)
  · have hqr : c.q v.val ∈ Set.Icc (0:ℝ) 1 := ⟨hq, (c.qr _ v.isLt).trans
      ((le_add_of_nonneg_right ha.le).trans (c.cap _ v.isLt))⟩
    exact diagonal r.side (fun z => Y z (c.q v.val)) H.hμ hp hq
      (H.cont _ hqr) (H.upper _ hqr) (fun a b => hr.2 _ a b hq h)
      (c.qr _ v.isLt) ha (c.cap _ v.isLt)

/-- Lift the scalar fork certificate to the actual edge and time indices.
The construction is independent of every current distribution. -/
theorem Certificate.choose [Fintype L] (H : Certificate g μ k Y)
    (A : Arms D L) (x : L → ℝ) (hx : ∀ l, 0 ≤ x l) (hr : Retained A)
    (c : E → Counts n) (hc : Aligned A x c)
    (hdeg : ∀ v, (univ.filter fun e => D.src e = v).card ≤ 2) :
    ∃ (s : E → ℕ → Side g) (P : E → ℕ → ℝ → ℝ), Rows A c μ k Y s P := by
  obtain ⟨s₀,_,P₀,_,hb₀,_,_,_,ht₀,_⟩ := H.fork 1 0 zero_le_one le_rfl (by norm_num)
  let f : Row g := ⟨s₀,P₀,1⟩
  let S (v : Fin n) := univ.filter fun e => D.src e = v
  let m (v : Fin n) (e : E) := oldMass A x e v
  have hn (v : Fin n) (e : E) : 0 ≤ m v e := old_nonneg A x hx e v
  have hm (v : Fin n) : ∑ e ∈ S v, m v e ≤ 1 := by
    rw [show S v = _ from rfl, sum_filter]
    exact entering_unit A x hx hr (fun e => (hc.unit e).le) v
  choose r hfirst hbudget hpairs using (fun v => select H (S v) (hdeg v) (m v) (hn v) (hm v))
  let t (v : Fin n) := propagate D v (r v) f
  have head (v : Fin n) (e : E) (he : D.src e = v) : t v e = r v e :=
    from_top (r v) f (show Top D v e e from ⟨he,Below.self⟩)
  have along (v : Fin n) (i e : E) (he : D.src e = D.dst i) (hne : D.dst i ≠ v) :
      t v e = t v i := propagate_branch (r v) f he hne
  have hdom (v u : Fin n) (h : Below D v u) :
      ∀ e, D.src e = u → (t v e).valid Y μ ∧ oldMass A x e v ≤ (t v e).m := by
    induction h with
    | self =>
      intro e he
      rw [head v e he]
      have h := hfirst v e (mem_filter.mpr ⟨mem_univ _,he⟩)
      exact ⟨h.2,h.1.ge⟩
    | down i hb ih =>
      intro e he
      have hne : D.dst i ≠ v := (hb.le.trans_lt (D.down i)).ne'
      rw [along v i e he hne]
      exact ⟨(ih i rfl).1,(old_along A x hx hr v he hne).trans (ih i rfl).2⟩
  have valid (v : Fin n) (e : E) :
      (t v e).valid Y μ ∧ (c e).q v.val ≤ (t v e).m := by
    by_cases h : Below D v (D.src e)
    · rw [← old_eq_counts A x e v _ (hc.activation e) h]
      exact hdom v _ h e rfl
    · have he : t v e = f := dite_eq_right (no_top h)
      rw [he]
      exact ⟨⟨hb₀,ht₀⟩,((c e).qr _ v.isLt).trans
        ((le_add_of_nonneg_right ((c e).an _ v.isLt)).trans ((c e).cap _ v.isLt))⟩
  let T (e : E) (i : ℕ) := if hi : i < n then t ⟨i,hi⟩ e else f
  have hT (e) (v : Fin n) : T e v.val = t v e := by simp [T]
  refine ⟨fun e i => (T e i).side, fun e i => (T e i).P, ⟨?_,?_,?_,?_,?_⟩⟩
  · intro e v
    rw [hT]
    obtain ⟨⟨h,_⟩,hm'⟩ := valid v e
    exact ⟨h.zero, fun a ha h' => h.nonneg _ ha (h'.trans hm'),
      fun a b ha hb h' => h.super a b ha hb (h'.trans hm')⟩
  · intro v i e he hne
    rw [hT, hT, along v i e he hne]
  · intro v
    unfold flow
    rw [← sum_filter]
    refine le_trans (le_of_eq ?_) (hbudget v)
    apply sum_congr rfl
    intro e he
    have hg := (mem_filter.mp he).2
    have hb : Below D v (D.src e) := hg.symm ▸ Below.self
    rw [hT,head v e hg, ← old_eq_counts A x e v _ (hc.activation e) hb]
  · intro e v
    rw [hT]
    exact test_of_valid H _ (valid v e).1 _ _ (valid v e).2
  · intro v l hbirth e d he hd
    subst v
    obtain ⟨i,hi,hi'⟩ := top_used A l false e he
    obtain ⟨j,hj,hj'⟩ := top_used A l true d hd
    have hne : i ≠ j := by
      rintro rfl
      exact (A.separate l i hi.1).elim hi' hj'
    rw [hT,hT]
    unfold t
    rw [from_top _ _ hi,from_top _ _ hj]
    exact hpairs _ i (mem_filter.mpr ⟨mem_univ _,hi.1⟩)
      j (mem_filter.mpr ⟨mem_univ _,hj.1⟩) hne

#print axioms Certificate.choose
end Sliced

/-! A single potential is the special case of a constant family. -/
variable {g μ k : ℝ} {Y : ℝ → ℝ}

/-- The one-point test for all states on a single branch. -/
def Diagonal (s : Side g) (P Y : ℝ → ℝ) (μ m : ℝ) : Prop :=
  ∀ q r a : ℝ, 0 ≤ q → q ≤ m → q ≤ r → 0 < a → r + a ≤ 1 →
    drop Y μ (P q) r a ≤ a * s.W (max (Y r - μ*q) 0)

/-- The only numerical hypotheses. A side with mass zero is allowed. -/
structure Certificate (g μ k : ℝ) (Y : ℝ → ℝ) : Prop where
  hg : 0 ≤ g
  hμ : 0 ≤ μ
  hk : 0 ≤ k
  cont : ContinuousOn Y (Set.Icc 0 1)
  upper : ∀ r ∈ Set.Icc (0:ℝ) 1, Y r ≤ 1
  start : Y 0 = 1
  finish : Y 1 ≤ μ-k
  fork : ∀ m n : ℝ, 0 ≤ m → 0 ≤ n → m+n ≤ 1 →
    ∃ s t : Side g, ∃ P Q : ℝ → ℝ, Bonus P m ∧ Bonus Q n ∧ P m + Q n ≤ k ∧
      Compatible s t ∧ Diagonal s P Y μ m ∧ Diagonal t Q Y μ n

variable {n : ℕ} {E L : Type} [Fintype E] {D : Tree (Fin n) E}

/-- The same selection supplies the schedule and the two-arm quotas. -/
structure Rows (A : Arms D L) (c : E → Counts n) (μ k : ℝ) (Y : ℝ → ℝ)
    (s : E → ℕ → Side g) (P : E → ℕ → ℝ → ℝ) : Prop where
  hf : ∀ e (v : Fin n), Bonus (P e v.val) ((c e).q v.val)
  hbranch : ∀ (v : Fin n) i e, D.src e = D.dst i → D.dst i ≠ v → P e v.val = P i v.val
  hbud : ∀ v : Fin n, flow D.src (fun e => P e v.val ((c e).q v.val)) v ≤ k
  test : ∀ e (v : Fin n), Test (s e v.val) ((c e).a v.val)
    (Y ((c e).r v.val) - μ*(c e).q v.val)
    (drop Y μ (P e v.val ((c e).q v.val)) ((c e).r v.val) ((c e).a v.val))
  hcomp : ∀ (v : Fin n) l, A.birth l = v → ∀ e f, A.w l false e ≠ 0 → A.w l true f ≠ 0 →
    Compatible (s e v.val) (s f v.val)

theorem Certificate.sliced (H : Certificate g μ k Y) :
    Sliced.Certificate g μ k (fun r _ => Y r) :=
  ⟨H.hg,H.hμ,H.hk,
    fun _ hq => H.cont.mono (Set.Icc_subset_Icc hq.1 le_rfl),
    fun _ hq r hr => H.upper r ⟨hq.1.trans hr.1,hr.2⟩,
    fun _ _ _ _ _ _ _ => le_rfl, H.start,H.finish,H.fork⟩

theorem Certificate.choose [Fintype L] (H : Certificate g μ k Y)
    (A : Arms D L) (x : L → ℝ) (hx : ∀ l, 0 ≤ x l) (hr : Retained A)
    (c : E → Counts n) (hc : Aligned A x c)
    (hdeg : ∀ v, (univ.filter fun e => D.src e = v).card ≤ 2) :
    ∃ (s : E → ℕ → Side g) (P : E → ℕ → ℝ → ℝ), Rows A c μ k Y s P := by
  obtain ⟨s,P,R⟩ := H.sliced.choose A x hx hr c hc hdeg
  exact ⟨s,P,R.hf,R.hbranch,R.hbud,R.test,R.hcomp⟩

#print axioms Certificate.choose
end WTAP.BinaryEnvelope
end
