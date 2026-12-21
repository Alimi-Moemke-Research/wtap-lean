module

public import Uniform.Frontier.RealGeometryCore

@[expose] public section


/-! A repair transfers part of the mass of each set to the same set
with a new label. The transfer is chosen to help every edge of a chain
at once. There is no divisibility assumption on the probabilities. -/
noncomputable section
namespace WTAP
open Finset
open scoped Classical

variable {E L : Type} [Fintype L]

/-- Ranking a finite type by a natural score, with injective tie breaking. -/
def rankBy {X : Type} [Fintype X] (score : X → ℕ) (s : X) : ℕ :=
  score s * Fintype.card X + (Fintype.equivFin X s).val

theorem rankBy_lt {X : Type} [Fintype X] (f : X → ℕ) {s t : X}
    (h : f s < f t) : rankBy f s < rankBy f t := by
  have hh := Nat.mul_le_mul_right (Fintype.card X) (show f s + 1 ≤ f t from h)
  rw [Nat.add_mul,one_mul] at hh
  have lt := (Fintype.equivFin X s).isLt
  unfold rankBy
  omega

theorem rankBy_inj {X : Type} [Fintype X] (f : X → ℕ) : Function.Injective (rankBy f) := by
  intro s t h
  rcases lt_trichotomy (f s) (f t) with hlt | heq | hgt
  · exact False.elim ((rankBy_lt f hlt).ne h)
  · unfold rankBy at h
    rw [heq] at h
    exact (Fintype.equivFin X).injective (Fin.ext (Nat.add_left_cancel h))
  · exact False.elim ((rankBy_lt f hgt).ne h.symm)

/-- Uniform upper and lower bounds on transferred mass. -/
structure Transfer (D : Law L) where
  w : Finset L → ℝ
  nonneg : ∀ s, 0 ≤ w s
  cap : ∀ s, w s ≤ D.p s

namespace Transfer
variable {D : Law L} (T : Transfer D)

def buy (l : L) : Law L where
  p t := D.p t - T.w t + ∑ s, if insert l s = t then T.w s else 0
  nonneg t := add_nonneg (sub_nonneg.mpr (T.cap t))
    (sum_nonneg fun s _ => by split <;> first | exact T.nonneg s | exact le_rfl)
  total := by
    rw [sum_add_distrib,sum_sub_distrib,sum_comm]
    simp [D.total]

theorem expect (l : L) (f : Finset L → ℝ) :
    ∑ t, (T.buy l).p t * f t =
      ∑ s, ((D.p s - T.w s)*f s + T.w s*f (insert l s)) := by
  simp only [buy,add_mul,sum_mul,sum_add_distrib]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp [ite_mul]

theorem event (l : L) (F : Finset L → Prop) [DecidablePred F] :
    (∑ t, if F t then (T.buy l).p t else 0) =
      ∑ s, ((if F s then D.p s - T.w s else 0) +
             (if F (insert l s) then T.w s else 0)) := by
  simpa only [mul_ite,mul_one,mul_zero] using T.expect l (fun s => if F s then 1 else 0)

theorem marg (l j : L) :
    (T.buy l).marg j ≤ D.marg j + if j = l then ∑ s, T.w s else 0 := by
  unfold Law.marg
  rw [T.event l (fun s => j ∈ s)]
  by_cases h : j = l
  · subst j
    rw [ite_eq_left rfl,← sum_add_distrib]
    apply sum_le_sum
    intro s _
    by_cases hmem : l ∈ s
    · simp [hmem,T.nonneg s]
    · simp [hmem]
  · rw [ite_eq_right h,add_zero]
    apply sum_le_sum
    intro s _
    by_cases hmem : j ∈ s <;> simp [h,hmem]

theorem preserves (l : L) (path : L → Finset E) (e : E) :
    (T.buy l).miss path e ≤ D.miss path e := by
  unfold Law.miss
  have eq := T.expect l (fun s => if covered path s e then 0 else 1)
  simp only [mul_ite,mul_one,mul_zero] at eq
  rw [eq]
  apply sum_le_sum
  intro s _
  by_cases h : covered path s e
  · obtain ⟨j,hj,hje⟩ := h
    have old : covered path s e := ⟨j,hj,hje⟩
    have new : covered path (insert l s) e := ⟨j,mem_insert_of_mem hj,hje⟩
    simp [old,new]
  · simp only [ite_eq_right h]
    split <;> linarith only [T.nonneg s]

theorem on_path (l : L) (path : L → Finset E) (e : E) (he : e ∈ path l) :
    (T.buy l).miss path e = D.miss path e -
      ∑ s ∈ univ.filter (fun t => ¬ covered path t e), T.w s := by
  have new (s : Finset L) : covered path (insert l s) e := ⟨l,mem_insert_self _ _,he⟩
  have eq := T.expect l (fun s => if covered path s e then 0 else 1)
  simp only [mul_ite,mul_one,mul_zero] at eq
  unfold Law.miss
  rw [eq,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  by_cases hh : covered path s e <;> simp [hh,new]

end Transfer

def Uses (D : Law L) (allowed : Finset L) : Prop :=
  ∀ s, 0 < D.p s → s ⊆ allowed

theorem Uses.buy {D : Law L} {allowed : Finset L} (h : Uses D allowed)
    (T : Transfer D) {l : L} (hl : l ∈ allowed) : Uses (T.buy l) allowed := by
  intro t ht
  by_contra he
  have z : D.p t ≤ 0 := le_of_not_gt (fun hp => he (h t hp))
  have hz : (∑ s, if insert l s = t then T.w s else 0) = 0 := by
    apply sum_eq_zero
    intro s _
    split
    next hi =>
      apply le_antisymm _ (T.nonneg s)
      exact (T.cap s).trans (le_of_not_gt (fun hp => he (hi ▸ insert_subset hl (h s hp))))
    · rfl
  change 0 < D.p t - T.w t + _ at ht
  rw [hz] at ht
  linarith only [z,ht,T.nonneg t]

def absent (D : Law L) (path : L → Finset E) (e : E) :=
  univ.filter (fun t => 0 < D.p t ∧ ¬ covered path t e)

/-- Sort the support by the number of already covered edges of the segment,
putting the zero-weight sets last. -/
theorem priority_order {path : L → Finset E} {allowed : Finset L} {seg : Finset E}
    {D : Law L} (hd : Uses D allowed) (h : Nested path allowed seg) :
    ∃ r : Finset L → ℕ, Function.Injective r ∧
      ∀ e ∈ seg, Orders.Initial r (absent D path e) := by
  let hits := fun s => seg.filter (covered path s)
  let score := fun s => if 0 < D.p s then (hits s).card else seg.card+1
  refine ⟨rankBy score,rankBy_inj _, ?_⟩
  intro e he s hs t hts
  obtain ⟨hp,hm⟩ := (mem_filter.mp hs).2
  have hsc : score t ≤ score s := le_of_not_gt fun hh => (rankBy_lt score hh).not_ge hts.le
  have ht : 0 < D.p t := by
    by_contra hn
    simp only [score,ite_eq_left hp,ite_eq_right hn] at hsc
    exact (Nat.not_succ_le_self _) (hsc.trans (card_le_card (filter_subset _ _)))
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
  simp only [score,ite_eq_left hp,ite_eq_left ht] at hsc
  exact (card_lt_card sub).not_ge hsc

theorem sum_absent (D : Law L) (path : L → Finset E) (e : E) (w : Finset L → ℝ)
    (hn : ∀ s, 0 ≤ w s) (hc : ∀ s, w s ≤ D.p s) :
    ∑ s ∈ absent D path e, w s = ∑ s ∈ univ.filter (fun t => ¬ covered path t e), w s := by
  unfold absent
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro s _
  by_cases hp : 0 < D.p s
  · simp [hp]
  · have hw := le_antisymm ((hc s).trans (le_of_not_gt hp)) (hn s)
    simp [hw]


/-- Lemma 2.1, including preservation of all other deficits and the
support invariant needed to perform the next repair. -/
theorem one_repair {path : L → Finset E} {allowed : Finset L} {seg : Finset E}
    {D : Law L} (hd : Uses D allowed) (h : Nested path allowed seg)
    (l : L) (hl : l ∈ allowed) (hseg : seg ⊆ path l) (b : ℝ) (hb : 0 ≤ b) :
    ∃ D' : Law L, Uses D' allowed ∧
     (∀ j, D'.marg j ≤ D.marg j + if j = l then b else 0) ∧
     (∀ e, D'.miss path e ≤ D.miss path e) ∧
     ∀ e ∈ seg, D'.miss path e = max (D.miss path e - b) 0 := by
  obtain ⟨r, hr, hinit⟩ := priority_order hd h
  let T : Transfer D := ⟨Orders.front r D.p b, Orders.front_nonneg D.nonneg,
    Orders.front_le _ _ _⟩
  have hw : ∑ s, T.w s ≤ b := by
    refine le_trans (Orders.sum_front hr D.nonneg hb univ
      (fun _ _ _ _ => mem_univ _)).le ?_
    exact min_le_right _ _
  refine ⟨T.buy l,hd.buy T hl,?_, T.preserves l path,?_⟩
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

#print axioms one_repair
end WTAP
end
