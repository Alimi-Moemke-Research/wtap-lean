module

public import Uniform.Frontier.TwoChains
public import Uniform.Frontier.BinaryEnvelope
public import Uniform.Frontier.BinaryShared

@[expose] public section

/-!
# Shared purchases from binary envelope tests

A fresh label has one chain of missing events on each arm. Full fresh
loads decrease down an arm, so multiplying the indicator of each event
by the reciprocal load preserves the order. The two-chain allocation
theorem then constructs the conditional offers required by sharedStep.
-/

noncomputable section
namespace WTAP.Local.Binary

open Finset Geometry BinaryEnvelope
open scoped Classical

variable {E L : Type} [Fintype L]

/-- Height on each atom includes its probability. -/
private def height (old : WTAP.Law L) (P : L → Finset E) (a : E → ℝ)
    (e : E) (s : Finset L) : ℝ :=
  if s ∈ Orders.missing old P e then old.p s / a e else 0

private theorem height_nonneg (old : WTAP.Law L) (P : L → Finset E) (a : E → ℝ)
    {e : E} (he : 0 < a e) (s : Finset L) :
    0 ≤ height old P a e s := by
  unfold height
  split
  · exact div_nonneg (old.nonneg s) he.le
  · exact le_rfl

private theorem height_sum (old : WTAP.Law L) (P : L → Finset E) (a : E → ℝ)
    (e : E) : (∑ s, height old P a e s) = old.miss P e / a e := by
  simp only [height, sum_ite_mem, univ_inter, ← sum_div, Orders.missing_total]

private theorem overlap (old : WTAP.Law L) (P : L → Finset E) (a : E → ℝ)
    {e f : E} (he : 0 < a e) (hf : 0 < a f) :
    max (old.miss P e + old.miss P f - 1) 0 / max (a e) (a f) ≤
      ∑ s, min (height old P a e s) (height old P a f s) := by
  let M := Orders.missing old P
  have hi : max (old.miss P e + old.miss P f - 1) 0 ≤ ∑ s ∈ M e ∩ M f, old.p s := by
    refine max_le ?_ (sum_nonneg fun s _ => old.nonneg s)
    have hu := sum_le_univ_sum_of_nonneg (s := M e ∪ M f) old.nonneg
    rw [old.total] at hu
    have hh := sum_union_inter (f := old.p) (s₁ := M e) (s₂ := M f)
    rw [show (∑ s ∈ M e, old.p s) = old.miss P e from Orders.missing_total old P e,
        show (∑ s ∈ M f, old.p s) = old.miss P f from Orders.missing_total old P f] at hh
    linarith only [hu,hh]
  refine (div_le_div_of_nonneg_right hi (he.le.trans (le_max_left _ _))).trans ?_
  rw [sum_div]
  refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := M e ∩ M f) fun s =>
    le_min (height_nonneg old P a he s) (height_nonneg old P a hf s))
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hse,hsf⟩ := mem_inter.mp hs
  rw [height, height, ite_eq_left hse, ite_eq_left hsf]
  exact le_min (div_le_div_of_nonneg_left (old.nonneg s) he (le_max_left _ _))
    (div_le_div_of_nonneg_left (old.nonneg s) hf (le_max_right _ _))

/-- Dividing the allocation by each positive atom mass gives conditional
intensities. Zero atoms are absent from every missing event. -/
private theorem clip_sum (old : WTAP.Law L) (P : L → Finset E) (a : E → ℝ)
    (e : E) (z : Finset L → ℝ) (hz : ∀ s, 0 ≤ z s) :
    (∑ s, min (z s) (height old P a e s)) =
      ∑ s ∈ Orders.missing old P e, old.p s * min (z s / old.p s) (1 / a e) := by
  rw [← sum_subset (subset_univ (Orders.missing old P e)) (by
    intro s _ hs
    rw [height, ite_eq_right hs, min_eq_right (hz s)])]
  apply sum_congr rfl
  intro s hs
  have hp : 0 < old.p s := (mem_filter.mp hs).2.1
  rw [height, ite_eq_left hs, mul_min_of_nonneg _ _ hp.le, mul_div_cancel₀ _ hp.ne',
    mul_one_div]

variable [Fintype E] [DecidableEq E] {n : ℕ} {T : Price.Tree (Fin n) E}
    (v : Fin n) (A : Price.Arms T L) {x : L → ℝ}

private def allFresh (x : L → ℝ) :=
  load (Joint.paths (path A) A.birth v) (fun i => x i.val)

private def sideRows (x : L → ℝ) (l : L) (j : Bool) :=
  univ.filter (fun e => A.w l j e ≠ 0 ∧ 0 < allFresh v A x e)

private theorem ordered (hx : ∀ l, 0 ≤ x l) (old : WTAP.Law L)
    (hused : Uses old (Joint.allow A.birth v.val)) (l : L) (hl : A.birth l = v) (j : Bool)
    {e f : E} (he : e ∈ sideRows v A x l j) (hf : f ∈ sideRows v A x l j)
    (h : T.src e ≤ T.src f) (s : Finset L) :
    height old (path A) (allFresh v A x) e s ≤ height old (path A) (allFresh v A x) f s := by
  obtain ⟨he',_⟩ := (mem_filter.mp he).2
  obtain ⟨hf',hm⟩ := (mem_filter.mp hf).2
  have hv : v ≤ T.src e := hl ▸ ((used_iff A _ _ _).mp he').1
  have ha : allFresh v A x f ≤ allFresh v A x e := by
    apply sum_le_sum
    intro i _
    by_cases hif : f ∈ path A i.val
    · have hie := earlier_cover A he' hf' h (i.property.le.trans hv) hif
      simp [Joint.paths,hif,hie]
    · by_cases hie : e ∈ path A i.val <;> simp [Joint.paths,hif,hie,hx]
  by_cases hs : s ∈ Orders.missing old (path A) e
  · obtain ⟨hp,hn⟩ := (mem_filter.mp hs).2
    have hsf : s ∈ Orders.missing old (path A) f := by
      refine mem_filter.mpr ⟨mem_univ _,hp,?_⟩
      rintro ⟨i,hi,hif⟩
      have hi' : A.birth i < v := (mem_filter.mp (hused s hp hi)).2
      exact hn ⟨i,hi,earlier_cover A he' hf' h (hi'.le.trans hv) hif⟩
    rw [height, height, ite_eq_left hs, ite_eq_left hsf]
    exact div_le_div_of_nonneg_left (old.nonneg s) hm ha
  · rw [height, ite_eq_right hs]
    exact height_nonneg _ _ _ hm s

private theorem intensity (hx : ∀ l, 0 ≤ x l) (old : WTAP.Law L)
    (hused : Uses old (Joint.allow A.birth v.val)) {g : ℝ} (hg : 0 ≤ g)
    (side : E → Side g) (l : L) (hl : A.birth l = v)
    (hcomp : ∀ e f, A.w l false e ≠ 0 → A.w l true f ≠ 0 → Compatible (side e) (side f))
    (δ : E → ℝ) (htest : ∀ e, Test (side e) (allFresh v A x e) (old.miss (path A) e) (δ e)) :
    ∃ z : Finset L → ℝ, (∀ s, 0 ≤ z s) ∧ (∑ s, old.p s * z s) ≤ g ∧
      ∀ e, 0 < allFresh v A x e → e ∈ path A l →
        δ e / allFresh v A x e ≤
          ∑ s ∈ Orders.missing old (path A) e, old.p s * min (z s) (1 / allFresh v A x e) := by
  let a := allFresh v A x
  let S := sideRows v A x l
  let H := height old (path A) a
  let q := fun e => δ e / a e
  have pos (j : Bool) (e : ↥(S j)) : 0 < a e.val := (mem_filter.mp e.property).2.2
  have chain (j : Bool) : TwoChains.Chain (fun e : ↥(S j) => H e.val) := by
    intro e f
    rcases le_total (T.src e.val) (T.src f.val) with he|hf
    · exact .inl (ordered v A hx old hused l hl j e.property f.property he)
    · exact .inr (ordered v A hx old hused l hl j f.property e.property hf)
  have nn (j : Bool) (e : ↥(S j)) : ∀ s, 0 ≤ H e.val s :=
    height_nonneg old (path A) a (pos j e)
  have single (j : Bool) (e : ↥(S j)) : q e.val ≤ g ∧ q e.val ≤ ∑ s, H e.val s := by
    refine ⟨(div_le_iff₀ (pos j e)).mpr ?_,?_⟩
    · rw [mul_comm]
      exact (htest e.val).cap (pos j e).le (old.miss_le_one _ _)
    · have h := (htest e.val).zero
      rw [max_eq_left (old.miss_nonneg _ _)] at h
      rw [show (∑ s, H e.val s) = _ from height_sum old (path A) a e.val]
      exact div_le_div_of_nonneg_right h (pos j e).le
  have pair (e : ↥(S false)) (f : ↥(S true)) :
      q e.val + q f.val ≤ g + ∑ s, min (H e.val s) (H f.val s) := by
    have hc := hcomp e.val f.val (mem_filter.mp e.property).2.1 (mem_filter.mp f.property).2.1
    have hp := (htest e.val).pair (htest f.val) hc (pos _ e) (pos _ f)
      (old.miss_le_one _ _) (old.miss_le_one _ _)
    exact hp.trans (add_le_add le_rfl (overlap old (path A) a (pos _ e) (pos _ f)))
  obtain ⟨w,hw,hg',h₀,h₁⟩ := TwoChains.allocate (chain false) (chain true) (nn false) (nn true)
    hg (fun e => q e.val) (fun f => q f.val) (single false) (single true) pair
  refine ⟨fun s => w s / old.p s, fun s => div_nonneg (hw s) (old.nonneg s),?_,?_⟩
  · refine le_trans (sum_le_sum fun s _ => ?_) hg'
    rcases (old.nonneg s).eq_or_lt with he|hp
    · rw [← he,zero_mul]
      exact hw s
    · exact (mul_div_cancel₀ _ hp.ne').le
  · intro e he hm
    rw [← clip_sum old (path A) (allFresh v A x) e w hw]
    obtain ⟨j,hj⟩ := (mem_filter.mp hm).2
    cases j
    · exact h₀ ⟨e,mem_filter.mpr ⟨mem_univ _,hj,he⟩⟩
    · exact h₁ ⟨e,mem_filter.mpr ⟨mem_univ _,hj,he⟩⟩

/-- The joint linear program needs the actual conditional offers, before
the local decomposition turns them into a distribution. -/
theorem offers_of_tests (hx : ∀ l, 0 ≤ x l) {g : ℝ} (hg : 0 ≤ g) (side : E → Side g)
    (hcomp : ∀ l, A.birth l = v → ∀ e f, A.w l false e ≠ 0 → A.w l true f ≠ 0 →
      Compatible (side e) (side f))
    {G : E → ℕ → ℝ → ℝ}
    (htest : ∀ e d, d ∈ Set.Icc (0:ℝ) 1 →
      Test (side e) (load (Joint.paths (path A) A.birth v) (fun i => x i.val) e) d (G e v.val d)) :
    ∀ old : WTAP.Law L, Uses old (Joint.allow A.birth v.val) →
      ∃ z : Joint.Fresh A.birth v → Finset L → ℝ,
        Offers (Joint.paths (path A) A.birth v) (fun i => x i.val)
          old.p (Orders.missing old (path A)) z g
          (fun e => G e v.val (old.miss (path A) e)) := by
  intro old hused
  let δ := fun e => G e v.val (old.miss (path A) e)
  have ht (e : E) : Test (side e) (allFresh v A x e) (old.miss (path A) e) (δ e) :=
    htest _ _ ⟨old.miss_nonneg _ _, old.miss_le_one _ _⟩
  choose z hz hb hd using fun i : Joint.Fresh A.birth v =>
    intensity v A hx old hused hg side i.val i.property (hcomp _ i.property) δ ht
  refine ⟨z,hz,hb,?_,fun e he i => hd i e he⟩
  intro e he
  change allFresh v A x e = 0 at he
  have h := (ht e).cap (he.ge) (old.miss_le_one _ _)
  rw [he,zero_mul] at h
  exact h

/-- All edge gains are realized simultaneously. A single envelope test
per edge and compatibility across each fresh link suffice. -/
theorem of_tests (hx : ∀ l, 0 ≤ x l) {g : ℝ} (hg : 0 ≤ g) (side : E → Side g)
    (hcomp : ∀ l, A.birth l = v → ∀ e f, A.w l false e ≠ 0 → A.w l true f ≠ 0 →
      Compatible (side e) (side f))
    {G : E → ℕ → ℝ → ℝ}
    (htest : ∀ e d, d ∈ Set.Icc (0:ℝ) 1 →
      Test (side e) (load (Joint.paths (path A) A.birth v) (fun i => x i.val) e) d (G e v.val d))
    (hdeg : (univ.filter fun e => T.src e = v).card ≤ 2) :
    SharedStep (path A) (Joint.allow A.birth) (Joint.J A.birth x g) G v.val := by
  exact sharedStep v A hdeg hx (offers_of_tests v A hx hg side hcomp htest)

#print axioms of_tests

end WTAP.Local.Binary
end
