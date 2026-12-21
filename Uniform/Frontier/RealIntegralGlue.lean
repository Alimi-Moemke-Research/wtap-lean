module

public import Uniform.Frontier.RealIntegralCore

@[expose] public section


/-! Gluing two integral distributions along a tight odd cut. -/
noncomputable section
namespace WTAP.Local.Signed
open Finset
open scoped Classical
variable {V K : Type} [Fintype K] {H S : Finset V} {A : K → V → ℤ}
    {b : V → ℤ} {x : K → ℝ}

omit [Fintype K] in
theorem restrict_sparse (hA : Sparse H A) (hs : S ⊆ H) : Sparse S A :=
  ⟨fun l v hv => hA.1 l v (hs hv), fun l =>
    (card_le_card (filter_subset_filter _ hs)).trans (hA.2 l)⟩

theorem restrict_feasible (hx : Feasible H A b x) (hs : S ⊆ H) : Feasible S A b x :=
  ⟨hx.nonneg, fun v hv => hx.eq v (hs hv), fun T hT => hx.odd T (hT.trans hs)⟩

theorem glue [DecidableEq V] {R : Finset V} {A' : K → V → ℤ} {b' : V → ℤ}
    (ho : ∀ v ∈ H \ S, v ∈ R ∧ b' v = b v ∧ ∀ l, A' l v = A l v)
    (hb : ∀ v ∈ H \ S, ∀ l, inside A S l → A l v ≠ 0 → l ∈ crossingLabels A S)
    (D F : Law (K → ℕ))
    (hd : ∀ i v, v ∈ S → eval A (fun l => D.out i l) v = (b v : ℝ))
    (hf : ∀ i v, v ∈ R → eval A' (fun l => F.out i l) v = (b' v : ℝ))
    (G : Law (D.ι × F.ι))
    (he : ∀ i l, l ∈ crossingLabels A S → D.out (G.out i).1 l = F.out (G.out i).2 l)
    (hm : ∀ l, G.avg (fun z => (D.out z.1 l : ℝ)) ≤ x l)
    (hn : ∀ l, G.avg (fun z => (F.out z.2 l : ℝ)) ≤ x l) : Solution H A b x := by
  let merge (p : D.ι × F.ι) (l : K) := if inside A S l then D.out p.1 l else F.out p.2 l
  refine ⟨G.map merge, ?_, ?_⟩
  · intro i v hv
    change eval A (fun l => (merge (G.out i) l : ℝ)) v = _
    by_cases h : v ∈ S
    · rw [← hd (G.out i).1 v h]
      apply sum_congr rfl
      intro l _
      by_cases hl : A l v = 0
      · simp [hl]
      · simp [merge,show inside A S l from ⟨v,h,hl⟩]
    · have hvs := mem_sdiff.mpr ⟨hv,h⟩
      obtain ⟨hR,hb',ha'⟩ := ho v hvs
      rw [← hb',← hf (G.out i).2 v hR]
      apply sum_congr rfl
      intro l _
      rw [ha']
      by_cases hl : A l v = 0
      · simp [hl]
      · by_cases hi : inside A S l
        · simp [merge,hi,he i l (hb v hvs l hi hl)]
        · simp [merge,hi]
  · intro l
    change G.avg (fun z => (merge z l : ℝ)) ≤ x l
    by_cases hi : inside A S l
    · simpa only [merge,hi,ite_true] using hm l
    · simpa only [merge,hi,ite_false] using hn l


/-- The extra equation at the contracted vertex fixes the number of crossing links. -/
theorem crossing_one {R : Finset V} {A' : K → V → ℤ} {b' : V → ℤ} {a : V}
    (ha : a ∈ R) (hg : ∀ l, A' l a = if l ∈ crossingLabels A S then 1 else 0)
    (hu : b' a = 1) (F : Law (K → ℕ))
    (hf : ∀ i v, v ∈ R → eval A' (fun l => F.out i l) v = (b' v : ℝ)) (i : F.ι) :
    ∑ l ∈ crossingLabels A S, F.out i l = 1 := by
  have hh := hf i a ha
  have h : (∑ l ∈ crossingLabels A S, (F.out i l : ℝ)) = 1 := by
    simpa only [eval,hg,hu,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_mul,one_mul,
      zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter] using hh
  exact_mod_cast h

end WTAP.Local.Signed
