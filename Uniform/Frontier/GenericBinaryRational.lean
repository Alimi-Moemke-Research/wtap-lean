module

public import Uniform.Frontier.BinaryUndirected
public import Uniform.Frontier.RecoveryMath
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Small rational distributions for any binary rounding factor

This ports the argument of WTAP/Rational.lean to the frontier interface.
The reduction to a rigid solution uses the existing recovery lemma.
The final support bound counts only original links, because rationalization
takes place after projection back to the original tree.

Put one nonnegative slack variable into each link inequality. This
gives a binary system with m = 1 + |L| equations and rational right
side. Eliminate columns until the solution is unique on its support.

The denominator estimate below uses fractional parts. After clearing
the input denominator, take the componentwise fractional parts of
successive integer multiples of the solution. Their images under the
binary system are integral and lie in the box {0,...,m}^m. Two such
images agree, so the two vectors of fractional parts agree by uniqueness.
The difference of the multipliers is the needed common denominator.
-/

namespace WTAP

open Finset
open scoped Classical
noncomputable section

namespace BinarySystem

variable {I J : Type} [Fintype I]

/-- Choose a minimal feasible support among subsets of the original
support, then apply the recovery theorem for a binary system. -/
private theorem rigidify (A : I → J → Prop) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (d : ℕ) (hd : 0 < d) (hint : ∀ j, ∃ z : ℤ, (d:ℝ) * total A x j = z) :
    ∃ y : I → ℝ, (∀ i, 0 ≤ y i) ∧ total A y = total A x ∧ pos y ⊆ pos x ∧ Rigid A y := by
  choose z hz using hint
  let S : Time.Schedule.System I J := ⟨fun i j => decide (A i j), fun j => (z j).toNat, d, hd⟩
  have he : S.mat = A := by funext i j; simp [S, Time.Schedule.System.mat]
  have hf : S.feasible x := by
    refine ⟨hx, fun j => ?_⟩
    rw [he]
    have hn : 0 ≤ total A x j :=
      sum_nonneg fun i _ => by split <;> first | exact hx _ | exact le_rfl
    have hz0 : 0 ≤ (z j : ℝ) := (mul_nonneg (Nat.cast_nonneg d) hn).trans_eq (hz j)
    change (d:ℝ) * total A x j = ((z j).toNat:ℝ)
    rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.cast_nonneg_iff.mp hz0)]
  let F := (pos x).powerset.filter S.possible
  have hxF : pos x ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,x,hf,Subset.rfl⟩
  obtain ⟨T,hT,hmin⟩ := F.exists_min_image Finset.card ⟨_,hxF⟩
  obtain ⟨hsub,hT'⟩ := mem_filter.mp hT
  have htx := mem_powerset.mp hsub
  have hm (y) (hy : S.feasible y) (hs : pos y ⊆ T) : ∀ i ∈ T, i ∈ pos y := by
    have hmem : pos y ∈ F := mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.trans hs htx),y,hy,Subset.rfl⟩
    exact fun _ hi => (eq_of_subset_of_card_le hs (hmin _ hmem)).symm ▸ hi
  obtain ⟨y,hy,hr,hrest,_⟩ := S.recovery T hT' hm
  refine ⟨y,hy.1,?_,Subset.trans (S.restrict_iff.mp hrest).2 htx,he ▸ hr⟩
  rw [← he]
  exact funext fun j => mul_left_cancel₀ (Nat.cast_pos.mpr S.positive).ne'
    ((hy.2 j).trans (hf.2 j).symm)

variable [Fintype J] {A : I → J → Prop} {x : I → ℝ}

theorem Rigid.card_le (h : Rigid A x) : (pos x).card ≤ Fintype.card J := by
  let v (i : pos x) (j : J) : ℝ := if A i.val j then 1 else 0
  have hli : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    let u (i : I) : ℝ := if hi : i ∈ pos x then g ⟨i,hi⟩ else 0
    have hs (i : I) (hi : i ∉ pos x) : u i = 0 := dite_eq_right hi
    have he (j : J) : total A u j = 0 := by
      unfold total
      rw [← sum_subset (subset_univ (pos x)) (by
        intro i _ hi
        simp [hs i hi])]
      rw [sum_subtype (pos x) (fun _ => Iff.rfl)]
      have ht := congrFun hg j
      rw [Finset.sum_apply] at ht
      refine Eq.trans (sum_congr rfl ?_) ht
      intro i _
      simp [v,u,i.property,mul_ite]
    intro i
    simpa [u,i.property] using h u hs he i.val
  simpa only [Fintype.card_coe, Module.finrank_pi] using hli.fintype_card_le_finrank


/-- The fractional remainder of the n-th multiple after scaling by d. -/
def residue (x : I → ℝ) (d n : ℕ) (i : I) := Int.fract ((n:ℝ) * (d * x i))

private theorem residue_off {i : I} (hx : ∀ i, 0 ≤ x i) (hi : i ∉ pos x) (d n : ℕ) :
    residue x d n i = 0 := by
  have he : x i = 0 := le_antisymm
    (le_of_not_gt (fun hp => hi (mem_filter.mpr ⟨mem_univ _,hp⟩))) (hx i)
  simp [residue,he]

omit [Fintype J] in
private theorem residue_bound (hx : ∀ i, 0 ≤ x i) (d n : ℕ) (j : J) :
    0 ≤ total A (residue x d n) j ∧ total A (residue x d n) j ≤ (pos x).card := by
  constructor
  · exact sum_nonneg fun i _ => by split <;> first | exact le_rfl | exact Int.fract_nonneg _
  · unfold total
    rw [← sum_subset (subset_univ (pos x)) (by
      intro i _ hi
      simp [residue_off hx hi])]
    have hc : ∀ i ∈ pos x, (if A i j then residue x d n i else 0) ≤ (1 : ℝ) := by
      intro i _
      split
      · exact (Int.fract_lt_one _).le
      · exact zero_le_one
    simpa using sum_le_card_nsmul _ _ _ hc

omit [Fintype J] in
private theorem residue_integer (d : ℕ) (hint : ∀ j, ∃ z : ℤ, (d:ℝ) * total A x j = z)
    (n : ℕ) (j : J) :
    ∃ z : ℤ, total A (residue x d n) j = (z : ℝ) := by
  obtain ⟨z,hz⟩ := hint j
  let m (i : I) : ℤ := ⌊(n:ℝ) * (d * x i)⌋
  refine ⟨n*z - ∑ i, if A i j then m i else 0, ?_⟩
  have he (i : I) : residue x d n i = (n:ℝ) * (d * x i) - 1 * (m i : ℝ) := by
    rw [one_mul]; rfl
  simp_rw [funext he, total_sub, total_scale, one_mul, hz]
  rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : A i j <;> simp [h]

omit [Fintype J] in
private theorem residue_fin (hx : ∀ i, 0 ≤ x i)
    (d : ℕ) (hint : ∀ j, ∃ z : ℤ, (d:ℝ) * total A x j = z)
    (n : ℕ) (j : J) :
    ∃ t : Fin ((pos x).card + 1), total A (residue x d n) j = (t.val : ℝ) := by
  obtain ⟨z,hz⟩ := residue_integer d hint n j
  obtain ⟨h0,h1⟩ := residue_bound (A := A) hx d n j
  rw [hz] at h0 h1
  have he : (z.toNat : ℝ) = (z : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.cast_nonneg_iff.mp h0)]
  have hn : z.toNat ≤ (pos x).card := Nat.cast_le.mp (he.le.trans h1)
  exact ⟨⟨z.toNat,Nat.lt_succ_of_le hn⟩,hz.trans he.symm⟩

/-- At most (m+1)^m distinct integer image vectors can occur, where m is
the number of equations. No denominator of an individual real weight
is assumed here. -/
theorem Rigid.denominator (h : Rigid A x) (hx : ∀ i, 0 ≤ x i)
    (d : ℕ) (hint : ∀ j, ∃ z : ℤ, (d:ℝ) * total A x j = z) :
    ∃ b : ℕ, 0 < b ∧ b ≤ (Fintype.card J + 1)^Fintype.card J ∧
      ∀ i, ∃ z : ℤ, (↑(d*b) : ℝ) * x i = z := by
  choose C hC using residue_fin hx d hint
  let B := ((pos x).card + 1)^Fintype.card J
  have size : Fintype.card (J → Fin ((pos x).card + 1)) < Fintype.card (Fin (B+1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨u,v,huv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun n : Fin (B+1) => C n.val) size
  have pair : ∃ n m : ℕ, n < m ∧ m ≤ B ∧ C n = C m := by
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact ⟨u.val,v.val,hlt,Nat.le_of_lt_succ v.isLt,he⟩
    · exact ⟨v.val,u.val,hgt,Nat.le_of_lt_succ u.isLt,he.symm⟩
  obtain ⟨n,m,hnm,hm,hc⟩ := pair
  have eq (j : J) : total A (residue x d m) j = total A (residue x d n) j := by
    rw [hC,hC,hc]
  let g (i : I) := residue x d m i - (1:ℝ) * residue x d n i
  have off (i : I) (hi : i ∉ pos x) : g i = 0 := by simp [g,residue_off hx hi]
  have zero (j : J) : total A g j = 0 := by
    unfold g
    rw [total_sub,one_mul,eq,sub_self]
  have hb : B ≤ (Fintype.card J + 1)^Fintype.card J :=
    Nat.pow_le_pow_left (Nat.succ_le_succ h.card_le) _
  refine ⟨m-n,Nat.sub_pos_of_lt hnm,(Nat.sub_le m n).trans (hm.trans hb),?_⟩
  intro i
  have hg := h g off zero i
  unfold g residue Int.fract at hg
  refine ⟨⌊(m:ℝ) * (d * x i)⌋ - ⌊(n:ℝ) * (d * x i)⌋,?_⟩
  rw [Nat.cast_mul, Nat.cast_sub hnm.le, Int.cast_sub]
  linarith only [hg]

/-- Every binary feasibility system with a rational right side admits
nonnegative small rational weights from any nonnegative solution. -/
theorem rationalize (A : I → J → Prop) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (d : ℕ) (hd : 0 < d) (hint : ∀ j, ∃ z : ℤ, (d:ℝ) * total A x j = z) :
    ∃ (y : I → ℝ) (b : ℕ), (∀ i, 0 ≤ y i) ∧ total A y = total A x ∧
      pos y ⊆ pos x ∧ (pos y).card ≤ Fintype.card J ∧
      0 < b ∧ b ≤ (Fintype.card J + 1)^Fintype.card J ∧
      ∀ i, ∃ z : ℤ, (↑(d*b) : ℝ) * y i = z := by
  obtain ⟨y,hy,he,hs,hr⟩ := rigidify A x hx d hd hint
  obtain ⟨b,hb,hb',hz⟩ := hr.denominator hy d (by rwa [he])
  exact ⟨y,b,hy,he,hs,hr.card_le,hb,hb',hz⟩

end BinarySystem

namespace Law

open BinarySystem
variable {L : Type} [Fintype L]

/-- Every entry is an integral multiple of 1/d when d is positive. -/
def HasDen (D : Law L) (d : ℕ) : Prop :=
  ∀ s, ∃ n : ℤ, (d : ℝ) * D.p s = (n : ℝ)

/-- Rationality of each entry, without a prescribed denominator. -/
def RatWeights (D : Law L) : Prop :=
  ∀ s, ∃ n : ℚ, D.p s = (n : ℝ)

/-- Every law with a positive common denominator has rational weights. -/
theorem HasDen.ratWeights {D : Law L} {d : ℕ} (h : D.HasDen d) (hd : 0 < d) :
    D.RatWeights := by
  intro s
  obtain ⟨n,hn⟩ := h s
  refine ⟨(n:ℚ)/d,?_⟩
  push_cast
  rw [← hn]
  exact (mul_div_cancel_left₀ (D.p s) (Nat.cast_pos.mpr hd).ne').symm

/-- An outcome has a normalization entry and its membership indicators.
A slack has just the indicator of its own marginal constraint. -/
private def feature : Finset L ⊕ L → Option L → Prop
  | .inl _, none => True
  | .inr _, none => False
  | .inl s, some l => l ∈ s
  | .inr t, some l => t = l

private theorem mass_row (x : Finset L ⊕ L → ℝ) :
    BinarySystem.total feature x none = ∑ s : Finset L, x (.inl s) := by
  rw [BinarySystem.total, Fintype.sum_sum_type]
  simp [feature]

private theorem link_row (x : Finset L ⊕ L → ℝ) (l : L) :
    BinarySystem.total feature x (some l) =
      (∑ s : Finset L, if l ∈ s then x (.inl s) else 0) + x (.inr l) := by
  rw [BinarySystem.total, Fintype.sum_sum_type]
  congr 1
  · apply sum_congr rfl
    intro s _
    by_cases h : l ∈ s <;> simp [feature,h]
  · have he : (∑ t : L, if feature (.inr t) (some l) then x (.inr t) else 0) =
        ∑ t : L, if t = l then x (.inr t) else 0 := by
      apply sum_congr rfl
      intro t _
      by_cases h : t = l <;> simp [feature,h]
    rw [he]
    simp

/-- Replace a law under rational marginal caps by a rational law supported
on at most one more outcome than the number of links. No new outcome is
introduced. The common denominator grows by a factor at most (m+1)^m. -/
theorem rational_domination (D : Law L) (c : L → ℝ) (hc : ∀ l, D.marg l ≤ c l)
    (d : ℕ) (hd : 0 < d) (hint : ∀ l, ∃ z : ℤ, (d:ℝ) * c l = z) :
    ∃ (D' : Law L) (b : ℕ), D'.support ⊆ D.support ∧ (∀ l, D'.marg l ≤ c l) ∧
      D'.support.card ≤ 1 + Fintype.card L ∧ D'.RatWeights ∧
      0 < b ∧ b ≤ (Fintype.card L + 2)^(Fintype.card L + 1) ∧ D'.HasDen (d*b) := by
  let x : Finset L ⊕ L → ℝ := Sum.elim D.p (fun l => c l - D.marg l)
  have hx : ∀ i, 0 ≤ x i := by
    rintro (s | l)
    · exact D.nonneg s
    · exact sub_nonneg.mpr (hc l)
  have hmass : BinarySystem.total feature x none = 1 := (mass_row x).trans D.total
  have hcap (l : L) : BinarySystem.total feature x (some l) = c l := by
    rw [link_row]
    change D.marg l + (c l - D.marg l) = c l
    ring
  have hsys : ∀ j, ∃ z : ℤ, (d:ℝ) * BinarySystem.total feature x j = z := by
    rintro (_|l)
    · exact ⟨d,by rw [hmass, mul_one, Int.cast_natCast]⟩
    · rw [hcap]; exact hint l
  obtain ⟨y,b,hy,he,hsub,hcard,hb,hb',hden⟩ := rationalize feature x hx d hd hsys
  have htotal : ∑ s : Finset L, y (.inl s) = 1 := by rw [← mass_row, he, hmass]
  let D' : Law L := ⟨fun s => y (.inl s),fun s => hy (.inl s),htotal⟩
  have hD' : D'.HasDen (d*b) := fun s => hden (.inl s)
  have hmem (s : Finset L) (hs : s ∈ D'.support) : Sum.inl s ∈ pos y :=
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2⟩
  rw [Fintype.card_option] at hcard hb'
  refine ⟨D', b, ?_, ?_, ?_, hD'.ratWeights (Nat.mul_pos hd hb), hb, hb', hD'⟩
  · intro s hs
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hsub (hmem s hs))).2⟩
  · intro l
    have hs : D'.marg l + y (.inr l) = c l := by
      exact (link_row y l).symm.trans ((congrFun he _).trans (hcap l))
    exact (le_add_of_nonneg_right (hy (.inr l))).trans_eq hs
  · rw [Nat.add_comm]
    apply le_trans _ hcard
    exact card_le_card_of_injOn Sum.inl (fun s hs => hmem s hs) Sum.inl_injective.injOn

end Law

theorem Law.HasDen.entries {L : Type} [Fintype L] {D : Law L} {d : ℕ}
    (h : D.HasDen d) (hd : 0 < d) (s : Finset L) :
    ∃ n : ℕ, n ≤ d ∧ D.p s = (n : ℝ) / d := by
  obtain ⟨z,hz⟩ := h s
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hp : D.p s ≤ 1 :=
    (single_le_sum (f := D.p) (fun i _ => D.nonneg i) (mem_univ s)).trans_eq D.total
  have hz0 : 0 ≤ (z:ℝ) := (mul_nonneg hd'.le (D.nonneg _)).trans_eq hz
  have he : (z.toNat : ℝ) = (z : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.cast_nonneg_iff.mp hz0)]
  refine ⟨z.toNat,Nat.cast_le (α := ℝ) |>.mp ?_,?_⟩
  · rw [he, ← hz]
    exact (mul_le_mul_of_nonneg_left hp hd'.le).trans_eq (mul_one _)
  · rw [he, ← hz, mul_div_cancel_left₀ _ hd'.ne']

namespace BinaryExpansion

open Undirected

variable {V E L : Type} [Fintype V] [Fintype E] [Fintype L]
    {T : E → Bool → V} {ρ : ℚ} {x : L → ℚ}

def inputDen (x : L → ℚ) (β : ℚ) := β.den * ∏ l, (x l).den

theorem inputDen_pos (x : L → ℚ) (β : ℚ) : 0 < inputDen x β :=
  Nat.mul_pos β.den_pos (prod_pos (fun l _ => (x l).den_pos))

theorem inputDen_clears (x : L → ℚ) (β : ℚ) (l : L) :
    ∃ z : ℤ, (inputDen x β : ℝ) * ((β:ℝ) * (x l:ℝ)) = z := by
  obtain ⟨t,ht⟩ := dvd_prod_of_mem (fun j => (x j).den) (mem_univ l)
  have he (v : ℚ) : (v.den : ℝ) * (v : ℝ) = (v.num : ℝ) := by
    exact_mod_cast v.den_mul_eq_num
  refine ⟨β.num * (x l).num * t,?_⟩
  rw [inputDen,ht]
  push_cast
  rw [← he β, ← he (x l)]
  ring

/-- Given any rational factor with a binary rounding proof, a feasible
rational Cut LP vector on the original tree admits at most one more
supported augmentation than there are links. The common denominator
and every numerator have polynomial bit length. -/
theorem rational_bits (hb : BinaryRounding (ρ : ℝ)) (hT : IsTree T)
    (ends : L → Bool → V) (hx : Cut (path T ends) (fun l => (x l : ℝ)))
    (t : ℕ) (u : L → ℕ) (ht : ρ.den ≤ 2^t) (hu : ∀ l, (x l).den ≤ 2^(u l)) :
    ∃ (D : Law L) (d : ℕ), (∀ s, 0 < D.p s → Augments T ends s) ∧
      (∀ l, D.marg l ≤ (ρ:ℝ) * x l) ∧ D.support.card ≤ 1 + Fintype.card L ∧
      0 < d ∧ d ≤ 2^(t + (∑ l, u l) + (Fintype.card L + 1)^2) ∧
      ∀ s, ∃ n : ℕ, n ≤ d ∧ D.p s = (n:ℝ) / d := by
  obtain ⟨D,hc,hm⟩ := distribution hb hT ends hx
  obtain ⟨D',b,hs,hm',hsize,_,hpos,hb',hd⟩ :=
    D.rational_domination _ hm _ (inputDen_pos x ρ) (inputDen_clears x ρ)
  have hp := Nat.mul_pos (inputDen_pos x ρ) hpos
  refine ⟨D',_,fun s h => hc s (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ _,h⟩))).2,
    hm',hsize,hp,?_,hd.entries hp⟩
  have hu' : (∏ l, (x l).den) ≤ 2 ^ ∑ l, u l := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun l _ => hu l)
  have he : Fintype.card L + 2 ≤ 2 ^ (Fintype.card L + 1) :=
    Nat.succ_le_of_lt Nat.lt_two_pow_self
  rw [pow_add, pow_add, sq, pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul ht hu') (hb'.trans (Nat.pow_le_pow_left he _))

end BinaryExpansion
end
end WTAP

#print axioms WTAP.Law.rational_domination
#print axioms WTAP.BinaryExpansion.rational_bits
