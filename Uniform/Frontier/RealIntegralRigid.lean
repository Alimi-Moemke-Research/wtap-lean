module

public import Uniform.Frontier.RealIntegralCore
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section


/-! # Integrality at a rigid point without a proper tight odd cut

Each coordinate is recovered from the degree equations and possibly the full
boundary equation by a linear functional. Replace each coefficient r of this
functional by floor(r) minus floor(-r). On every column of the signed incidence
matrix the new functional has exactly twice the previous value. Its parity
defines a cut with no positive crossing variable, so the odd cuts imply that
its value on the right hand side is even.
-/

noncomputable section
namespace WTAP.Local.Signed

open Finset
open scoped Classical

variable {V K : Type} [Fintype K]

private def dbl (r : ℝ) : ℤ := ⌊r⌋ - ⌊-r⌋

private lemma dbl_neg (r : ℝ) : dbl (-r) = -dbl r := by
  simp [dbl]

private lemma dbl_add (r : ℝ) (z : ℤ) : dbl (r + z) = dbl r + 2*z := by
  have hn : -(r + (z : ℝ)) = -r + (-z : ℤ) := by push_cast; ring
  unfold dbl
  rw [hn,Int.floor_add_intCast,Int.floor_add_intCast]
  ring

private lemma dbl_int (z : ℤ) : dbl (z : ℝ) = 2*z := by
  simpa [show dbl 0 = 0 by simp [dbl]] using dbl_add 0 z

private lemma dbl_pair {x y : ℝ} {k : ℤ} (h : x + y = k) : dbl x + dbl y = 2*k := by
  have he : x = -y + k := by linarith
  rw [he,dbl_add,dbl_neg]; ring

private lemma dbl_unit (x : ℝ) {a : ℤ} (h : a = -1 ∨ a = 1) :
    dbl (x * a) = dbl x * a := by
  rcases h with rfl | rfl <;> simp [dbl_neg]

private lemma val_sign {a : ℤ} (h : -1 ≤ a ∧ a ≤ 1) (hn : a ≠ 0) : a = -1 ∨ a = 1 := by
  omega

private lemma signed_round (H : Finset V) (a : V → ℤ) (p : V → ℝ) (r : ℝ)
    (hu : ∀ v ∈ H, -1 ≤ a v ∧ a v ≤ 1)
    (hc : (H.filter (fun v => a v ≠ 0)).card ≤ 2)
    {k : ℤ} (h : (∑ v ∈ H, p v * a v) + (if Odd (∑ v ∈ H, a v) then r else 0) = k) :
    (∑ v ∈ H, dbl (p v) * a v) + (if Odd (∑ v ∈ H, a v) then dbl r else 0) = 2*k := by
  let S := H.filter (fun v => a v ≠ 0)
  have ss : S ⊆ H := filter_subset _ _
  have hs (v) (hv : v ∈ H) (hn : v ∉ S) : a v = 0 :=
    by_contra fun ha => hn (mem_filter.mpr ⟨hv,ha⟩)
  have hu' (v) (hv : v ∈ S) : a v = -1 ∨ a v = 1 :=
    val_sign (hu v (ss hv)) (mem_filter.mp hv).2
  have eq₀ : ∑ v ∈ S, a v = ∑ v ∈ H, a v := sum_subset ss hs
  have eq₁ : ∑ v ∈ S, p v * a v = ∑ v ∈ H, p v * a v := by
    exact sum_subset ss fun v hv hn => by rw [hs v hv hn, Int.cast_zero,mul_zero]
  have eq₂ : ∑ v ∈ S, dbl (p v) * a v = ∑ v ∈ H, dbl (p v) * a v := by
    exact sum_subset ss fun v hv hn => by rw [hs v hv hn,mul_zero]
  rw [← eq₀,← eq₁] at h
  rw [← eq₀,← eq₂]
  change S.card ≤ 2 at hc
  by_cases h0 : S.card = 0
  · have e := card_eq_zero.mp h0
    simp [e] at h
    have hk : k = 0 := by exact_mod_cast h.symm
    simp [e,hk]
  by_cases h1 : S.card = 1
  · obtain ⟨u,he⟩ := card_eq_one.mp h1
    have hu'' := hu' u (he.symm ▸ mem_singleton_self u)
    have ho : Odd (a u) := by rw [Int.odd_iff]; omega
    rw [he, sum_singleton, sum_singleton, ite_eq_left ho] at h ⊢
    rw [← dbl_unit _ hu'']
    exact dbl_pair h
  obtain ⟨u,v,huv,he⟩ := card_eq_two.mp (show S.card = 2 by omega)
  have h₁ := hu' u (he.symm ▸ mem_insert_self _ _)
  have h₂ := hu' v (he.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have ho : ¬ Odd (a u + a v) := by rw [Int.odd_iff]; omega
  rw [he, sum_pair huv, sum_pair huv, ite_eq_right ho, add_zero] at h ⊢
  rw [← dbl_unit _ h₁, ← dbl_unit _ h₂]
  exact dbl_pair h

private lemma dot_mod (H : Finset V) (p a : V → ℤ) :
    (∑ v ∈ H, p v * a v) % 2 = (∑ v ∈ H with Odd (p v), a v) % 2 := by
  rw [sum_filter]
  induction H using Finset.induction_on with
  | empty => simp
  | @insert v H hv ih =>
    rw [sum_insert hv, sum_insert hv, Int.add_emod, ih, Int.mul_emod]
    conv_rhs => rw [Int.add_emod]
    by_cases h : Odd (p v)
    · rw [ite_eq_left h, Int.odd_iff.mp h]
      simp
    · rw [ite_eq_right h, Int.even_iff.mp (Int.not_odd_iff_even.mp h)]
      simp


variable {H : Finset V} {A : K → V → ℤ} {b : V → ℤ} {x : K → ℝ}

private theorem zero_cut (hx : Feasible H A b x) {S : Finset V} (hs : S ⊆ H)
    (hz : ∀ l, x l ≠ 0 → (∑ v ∈ S, A l v) % 2 = 0) : (∑ v ∈ S, b v) % 2 = 0 := by
  apply Int.even_iff.mp
  apply Int.not_odd_iff_even.mp
  intro ho
  have hc := hx.odd S hs ho
  have ht : boundary A x S = 0 := by
    unfold boundary
    apply sum_eq_zero
    intro l _
    by_cases h : x l = 0
    · simp [h]
    · simp [Int.odd_iff, hz l h]
  linarith

/-- If the multiplier of the whole boundary is odd, use the complementary shore. -/
private theorem right_even (hx : Feasible H A b x) (q : V → ℤ) (s : ℤ)
    (ht : ¬Tight H A b x H → s = 0)
    (he : ∀ l, x l ≠ 0 → Even ((∑ v ∈ H, q v * A l v) +
      (if Odd (∑ v ∈ H, A l v) then s else 0))) :
    Even ((∑ v ∈ H, q v * b v) + s) := by
  let S := H.filter (fun v => Odd (q v))
  have hs : S ⊆ H := filter_subset _ _
  have e0 (l) (hl : x l ≠ 0) : ((∑ v ∈ S, A l v) +
      (if Odd (∑ v ∈ H, A l v) then s else 0)) % 2 = 0 := by
    have hh := Int.even_iff.mp (he l hl)
    rw [Int.add_emod, dot_mod] at hh
    rw [Int.add_emod]
    exact hh
  rw [Int.even_iff, Int.add_emod, dot_mod]
  change ((∑ v ∈ S, b v) % 2 + s % 2) % 2 = 0
  by_cases ho : Odd s
  · have hhh : Tight H A b x H := by
      by_contra hn
      simp [ht hn] at ho
    have hb := Int.odd_iff.mp hhh.2.1
    have hS : (∑ v ∈ H \ S, b v) % 2 = 0 := by
      refine zero_cut hx sdiff_subset ?_
      intro l hl
      have hw := e0 l hl
      have eq := sum_sdiff hs (f := A l)
      simp only [Int.odd_iff] at hw ho
      split at hw <;> omega
    rw [Int.odd_iff] at ho
    have eq := sum_sdiff hs (f := b)
    omega
  · have h0 := Int.even_iff.mp (Int.not_odd_iff_even.mp ho)
    have hS : (∑ v ∈ S, b v) % 2 = 0 := by
      refine zero_cut hx hs ?_
      intro l hl
      have hw := e0 l hl
      split at hw <;> omega
    simp [hS,h0]


/-- At a tight singleton, all positive coordinates meeting the row have the
    same sign. The singleton constraint is redundant in a tangent direction. -/
private theorem singleton_tangent (hA : Sparse H A) (hx : Feasible H A b x)
    {d : K → ℝ} (hd : ∀ l, x l = 0 → d l = 0) (he : ∀ v ∈ H, eval A d v = 0)
    {v : V} (ht : Tight H A b x {v}) : boundary A d {v} = 0 := by
  have hv := ht.1 (mem_singleton_self v)
  have ho : Odd (b v) := by simpa using ht.2.1
  let s : ℤ := if b v < 0 then -1 else 1
  have hs : 1 ≤ s * b v := by
    unfold s
    rw [Int.odd_iff] at ho
    split <;> simp only [one_mul, neg_mul] <;> omega
  have hs' : (1:ℝ) ≤ (s:ℝ) * b v := by exact_mod_cast hs
  have sn : s = -1 ∨ s = 1 := by unfold s; split <;> simp
  let gap (l : K) := (if Odd (A l v) then (1:ℝ) else 0) - s * (A l v : ℝ)
  have hg (l : K) : 0 ≤ gap l := by
    have hu := hA.1 l v hv
    have hh : A l v = -1 ∨ A l v = 0 ∨ A l v = 1 := by omega
    rcases sn with hs|hs <;> rcases hh with ha|ha|ha <;>
      norm_num [gap,hs,ha,Int.odd_iff]
  have gap_sum (y : K → ℝ) :
      ∑ l, gap l * y l = boundary A y {v} - s * eval A y v := by
    simp [boundary, eval, gap, sub_mul, ite_mul, mul_sum, sum_sub_distrib,mul_assoc]
  have hnn (l : K) (_ : l ∈ univ) := mul_nonneg (hg l) (hx.nonneg l)
  have h0 : ∑ l, gap l * x l = 0 := by
    rw [gap_sum,hx.eq v hv,ht.2.2]
    have hn := sum_nonneg hnn
    rw [gap_sum,hx.eq v hv,ht.2.2] at hn
    linarith
  have hz : ∑ l, gap l * d l = 0 := by
    apply sum_eq_zero
    intro l hl
    have h := (sum_eq_zero_iff_of_nonneg hnn).mp h0 l hl
    exact mul_eq_zero.mpr ((mul_eq_zero.mp h).imp_right (hd l))
  simpa [gap_sum, he v hv] using hz


private def testRows (H : Finset V) (A : K → V → ℤ) (b : V → ℤ) (x : K → ℝ) :
    (K → ℝ) →ₗ[ℝ] (V → ℝ) × ℝ × (K → ℝ) where
  toFun d := (fun v => if v ∈ H then eval A d v else 0,
    if Tight H A b x H then boundary A d H else (0 : ℝ),
    fun l => if x l = 0 then d l else 0)
  map_add' d f := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext v
      by_cases h : v ∈ H <;> simp [h, eval, mul_add, sum_add_distrib]
    · by_cases h : Tight H A b x H
      · simp only [h, ite_true, Prod.fst_add, Prod.snd_add, boundary,Pi.add_apply, ← sum_add_distrib]
        apply sum_congr rfl
        intro l _
        split <;> simp
      · simp [h]
    · ext l
      by_cases h : x l = 0 <;> simp [h]
  map_smul' t d := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext v
      by_cases h : v ∈ H <;> simp [h, eval, mul_sum, mul_left_comm]
    · by_cases h : Tight H A b x H <;> simp [h,boundary,mul_sum,mul_ite]
    · ext l
      by_cases h : x l = 0 <;> simp [h]

private theorem ker_zero (hA : Sparse H A) (hx : Feasible H A b x)
    (hr : Rigid H A b x) (hn : ¬ Splittable H A b x) :
    LinearMap.ker (testRows H A b x) = ⊥ := by
  apply eq_bot_iff.mpr
  intro d hd
  rw [LinearMap.mem_ker] at hd
  have he (v) (hv : v ∈ H) : eval A d v = 0 := by
    simpa [testRows,hv] using congrFun (congrArg Prod.fst hd) v
  have hf (l) (hl : x l = 0) : d l = 0 := by
    simpa [testRows,hl] using congrFun (congrArg Prod.snd (congrArg Prod.snd hd)) l
  have ho (S) (hs : Tight H A b x S) : boundary A d S = 0 := by
    by_cases h : S = H
    · subst S
      simpa [testRows,hs] using congrArg Prod.fst (congrArg Prod.snd hd)
    by_cases h1 : S.card = 1
    · obtain ⟨v,rfl⟩ := card_eq_one.mp h1
      exact singleton_tangent hA hx hf he hs
    have h0 : S.card ≠ 0 := by
      intro hz
      have hh := hs.2.1
      simp [card_eq_zero.mp hz] at hh
    have hh : S.card < H.card :=
      lt_of_le_of_ne (card_le_card hs.1) (fun hcard =>
        h (eq_of_subset_of_card_le hs.1 hcard.ge))
    exact (hn ⟨S,hs,by omega,hh⟩).elim
  exact show d = 0 from funext (hr d hf he ho)


variable [DecidableEq V] [DecidableEq K]

/-- Recover any one coordinate from the equations on the positive support. -/
private theorem dual (hA : Sparse H A) (hx : Feasible H A b x)
    (hr : Rigid H A b x) (hn : ¬ Splittable H A b x) (k : K) :
    ∃ (p : V → ℝ) (r : ℝ), (¬Tight H A b x H → r = 0) ∧
      ∀ l, x l ≠ 0 → (∑ v ∈ H, p v * A l v) +
      (if Odd (∑ v ∈ H, A l v) then r else 0) = (if l = k then 1 else 0) := by
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _ (ker_zero hA hx hr hn)
  let a (v : V) : (V → ℝ) × ℝ × (K → ℝ) :=
    (fun u => if v = u then 1 else 0,0,0)
  let c : (V → ℝ) × ℝ × (K → ℝ) :=
    (0,if Tight H A b x H then 1 else 0,0)
  refine ⟨fun v => g (a v) k,g c k,?_,?_⟩
  · intro hn'
    have h : c = 0 := by simp [c,hn']
    simp [h]
  intro l hl
  let d : K → ℝ := fun i => if l = i then 1 else 0
  let o : ℝ := if Odd (∑ v ∈ H, A l v) then 1 else 0
  have hh : testRows H A b x d = (∑ v ∈ H, (A l v : ℝ) • a v) + o • c := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext u
      simp [testRows,eval,d,a,c,Prod.fst_sum,Pi.smul_apply,Finset.sum_apply,mul_ite]
    · by_cases ht : Tight H A b x H
      · simp [testRows,d,ht,boundary,a,c,Prod.snd_sum]
        rw [sum_eq_single l]
        · simp [o]
        · intro i _ hi
          simp [Ne.symm hi]
        · simp
      · simp [testRows,d,ht,a,c,Prod.snd_sum]
    · ext i
      by_cases hi : l = i
      · subst i
        simp [testRows,d,hl,a,c,Prod.snd_sum]
      · simp [testRows,d,hi,a,c,Prod.snd_sum]
  have hid : g (testRows H A b x d) = d := LinearMap.congr_fun hg d
  rw [hh,map_add,map_sum,map_smul] at hid
  simp_rw [map_smul] at hid
  have he := congrFun hid k
  simpa only [smul_eq_mul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    o, d, ite_mul, one_mul,zero_mul,mul_comm] using he


omit [DecidableEq V] [DecidableEq K] in
private theorem aggregate (hx : Feasible H A b x) (q : V → ℤ) (s : ℤ)
    (ht : ¬Tight H A b x H → s = 0) :
    (((∑ v ∈ H, q v * b v) + s : ℤ) : ℝ) =
      ∑ l, (((∑ v ∈ H, q v * A l v) +
        (if Odd (∑ v ∈ H, A l v) then s else 0) : ℤ) : ℝ) * x l := by
  have hh : (s : ℝ) * boundary A x H = s := by
    by_cases h : Tight H A b x H
    · simp [h.2.2]
    · simp [ht h]
  have hsum : (∑ v ∈ H, (q v : ℝ) * (b v : ℝ)) =
      ∑ l, (∑ v ∈ H, (q v : ℝ) * (A l v : ℝ)) * x l := by
    simp only [sum_mul]
    rw [sum_comm (t := H)]
    apply sum_congr rfl
    intro v hv
    rw [← hx.eq v hv]
    simp only [eval, mul_sum, mul_assoc]
  simp only [Int.cast_add,Int.cast_sum,Int.cast_mul,add_mul,sum_add_distrib,hsum]
  congr 1
  simpa only [boundary,mul_sum, mul_ite, mul_zero, apply_ite (Int.cast : ℤ → ℝ),
    Int.cast_zero, ite_mul, zero_mul] using hh.symm

private theorem coordinate_integral (hA : Sparse H A) (hx : Feasible H A b x)
    (hr : Rigid H A b x) (hn : ¬ Splittable H A b x) (k : K) :
    ∃ z : ℕ, (z : ℝ) = x k := by
  obtain ⟨p,r,ht,he⟩ := dual hA hx hr hn k
  let q := fun v => dbl (p v)
  let s := dbl r
  have hs : ¬Tight H A b x H → s = 0 := by
    intro h
    simp [s,ht h,dbl]
  have hd (l : K) (hl : x l ≠ 0) :
      (∑ v ∈ H, q v * A l v) + (if Odd (∑ v ∈ H, A l v) then s else 0) =
        2 * (if l = k then (1:ℤ) else 0) := by
    apply signed_round H _ p r (hA.1 l) (hA.2 l)
    simpa using he l hl
  have hev : Even ((∑ v ∈ H, q v * b v) + s) := by
    apply right_even hx q s hs
    intro l hl
    rw [hd l hl,two_mul]
    exact ⟨_,rfl⟩
  obtain ⟨z,hz⟩ := hev
  have hh := aggregate hx q s hs
  rw [hz] at hh
  have hclaim : ((z + z : ℤ) : ℝ) = 2 * x k := by
    rw [hh]
    calc
      _ = ∑ l, if l = k then (2 : ℝ) * x l else 0 := by
        apply sum_congr rfl
        intro l _
        by_cases hl : x l = 0
        · simp [hl]
        · rw [hd l hl]
          by_cases h : l = k <;> simp [h]
      _ = _ := by simp
  have heq : (z : ℝ) = x k := by rw [Int.cast_add] at hclaim; linarith
  have hzn : (0 : ℤ) ≤ z := by exact_mod_cast ((hx.nonneg k).trans_eq heq.symm)
  exact ⟨z.toNat,by rw [← heq]; exact_mod_cast Int.toNat_of_nonneg hzn⟩

/-- Rigidity without a proper nontrivial tight odd cut forces integrality. -/
theorem unsplit_rigid (hA : Sparse H A) (hx : Feasible H A b x)
    (hr : Rigid H A b x) (hn : ¬ Splittable H A b x) : Solution H A b x := by
  choose z hz using coordinate_integral hA hx hr hn
  refine ⟨Law.point z, ?_, ?_⟩
  · intro _ v hv
    change eval A (fun l => (z l : ℝ)) v = _
    simp only [hz]
    exact hx.eq v hv
  · intro l
    exact ((Law.point z).avg_const (z l)).le.trans_eq (hz l)

end WTAP.Local.Signed
end
