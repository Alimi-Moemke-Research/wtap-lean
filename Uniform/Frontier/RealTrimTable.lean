module

public import Uniform.Frontier.RealTrim

@[expose] public section


/-!
The common grid identifies every real portion with one integer label.
It preserves the parent link, interval width and retained edge tests.
Adapted from Time.Trim and Time.TrimTable.
-/
namespace WTAP.Time.TrimData
open Finset
variable {L E : Type} (T : TrimData L E) [Fintype L] [Fintype E]

section
variable {T} {path : L → Finset E} {x : L → ℝ} (h : T.Fits path x)
include h

omit [Fintype L] [Fintype E] in
theorem Fits.mass (e : E) (l : L) :
    (T.d:ℝ) * Trim.mass path x e l = T.mass e l := by
  classical
  simp only [Trim.mass,TrimData.mass,h.2]
  split <;> simp [h.1]

omit [Fintype E] in
theorem Fits.keep (e : E) (l : L) :
    (T.d:ℝ) * Trim.keep path T.key x e l = T.keep e l := by
  have hd : (0:ℝ) ≤ T.d := by positivity
  have hm : (T.d:ℝ) * ∑ j ∈ univ.filter (fun j => T.key j < T.key l),
      Trim.mass path x e j = T.earlier e l := by
    rw [mul_sum,earlier,Nat.cast_sum]
    exact sum_congr rfl fun j _ => h.mass e j
  unfold Trim.keep Orders.front TrimData.keep
  rw [mul_min_of_nonneg _ _ hd,mul_max_of_nonneg _ _ hd,mul_zero,mul_sub,mul_one,hm,
    h.mass,Nat.cast_min]
  by_cases hs : T.earlier e l ≤ T.d
  · rw [Nat.cast_sub hs,max_eq_right (sub_nonneg.mpr (by exact_mod_cast hs))]
  · have ht : (T.d:ℝ) ≤ T.earlier e l := by exact_mod_cast le_of_not_ge hs
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge hs),Nat.cast_zero,max_eq_left (sub_nonpos.mpr ht)]

theorem Fits.encode {l : L} {t : ℝ} (ht : t ∈ Trim.ends path T.key x l) :
    ∃ a ∈ T.ends l, (T.d:ℝ)*t = a := by
  have hd : (0:ℝ) < T.d := by exact_mod_cast T.positive
  obtain ⟨a,ha,he⟩ : ∃ a ∈ insert (T.weight l) (univ.image fun e => T.keep e l),
      (T.d:ℝ)*t = a := by
    rcases mem_insert.mp (mem_filter.mp ht).1 with rfl|hh
    · exact ⟨_,mem_insert_self _ _,h.1 l⟩
    obtain ⟨e,_,rfl⟩ := mem_image.mp hh
    exact ⟨_,mem_insert_of_mem (mem_image_of_mem _ (mem_univ e)),h.keep e l⟩
  have hp : (0:ℝ) < a := he ▸ mul_pos hd (Trim.ends_pos ht)
  exact ⟨a,mem_filter.mpr ⟨ha,by exact_mod_cast hp⟩,he⟩

theorem Fits.decode (hc : Cut path x) {l : L} {a : ℕ} (ha : a ∈ T.ends l) :
    ∃ t ∈ Trim.ends path T.key x l, (T.d:ℝ)*t = a := by
  classical
  obtain ⟨ha,hp⟩ := mem_filter.mp ha
  have pos {t : ℝ} (he : (T.d:ℝ)*t = a) : 0 < t :=
    pos_of_mul_pos_right (he.symm ▸ (show (0:ℝ) < a by exact_mod_cast hp)) (by positivity)
  rcases mem_insert.mp ha with he|ha
  · have he' := (h.1 l).trans (congrArg Nat.cast he.symm)
    exact ⟨x l,mem_filter.mpr ⟨mem_insert_self _ _,pos he'⟩,he'⟩
  obtain ⟨e,_,he⟩ := mem_image.mp ha
  have he' := (h.keep e l).trans (congrArg Nat.cast he)
  exact ⟨_,(Trim.keep_boundary hc T.key e l).resolve_left (pos he').ne',he'⟩

theorem Fits.matches (hc : Cut path x) :
    ∃ φ : Trim.Portion path T.key x ≃ T.Label, ∀ p,
      (φ p).1 = p.1 ∧ (T.d:ℝ)*p.2.val = (φ p).2.val := by
  choose a ha he using fun (l : L) (t : ↥(Trim.ends path T.key x l)) => h.encode t.property
  let f := fun l (t : ↥(Trim.ends path T.key x l)) => (⟨a l t,ha l t⟩ : ↥(T.ends l))
  have hd : (0:ℝ) < T.d := by exact_mod_cast T.positive
  have hf (l : L) : Function.Bijective (f l) := by
    constructor
    · intro t s hh
      apply Subtype.ext
      apply mul_left_cancel₀ hd.ne'
      rw [he l t, he l s]
      exact congrArg (fun r : ↥(T.ends l) => (r.val:ℝ)) hh
    · intro u
      obtain ⟨t,ht,hh⟩ := h.decode hc u.property
      refine ⟨⟨t,ht⟩,Subtype.ext (Nat.cast_injective (R := ℝ) ?_)⟩
      exact (he l ⟨t,ht⟩).symm.trans hh
  exact ⟨Equiv.sigmaCongrRight fun l => Equiv.ofBijective (f l) (hf l),fun p => ⟨rfl,he _ _⟩⟩
end

section
variable {T} {path : L → Finset E} {x : L → ℝ} (h : T.Fits path x)
include h

theorem Fits.previous (hc : Cut path x) {l : L} {t : ℝ}
    (ht : t ∈ Trim.ends path T.key x l) {a : ℕ} (he : (T.d:ℝ) * t = a) :
    (T.d:ℝ) * Trim.start (Trim.ends path T.key x l) t = T.previous l a := by
  classical
  have hd : (0:ℝ) < T.d := by exact_mod_cast T.positive
  have hp : 0 < t := Trim.ends_pos ht
  let S := Trim.ends path T.key x l
  let b := Trim.start S t
  let c := T.previous l a
  apply le_antisymm
  · have hb : b ∈ insert 0 (S.filter (fun s => s < t)) := max'_mem _ _
    rcases mem_insert.mp hb with hb|hb
    · change (T.d:ℝ)*b ≤ _
      rw [hb,mul_zero]
      positivity
    obtain ⟨u,hu,hb'⟩ := h.encode (mem_filter.mp hb).1
    have hl : (u:ℝ) < a := by
      rw [← hb',← he]
      exact mul_lt_mul_of_pos_left (mem_filter.mp hb).2 hd
    have hm : u ≤ c := le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hu,by exact_mod_cast hl⟩))
    exact hb'.trans_le (by exact_mod_cast hm)
  · have hb : c ∈ insert 0 ((T.ends l).filter (· < a)) := max'_mem _ _
    rcases mem_insert.mp hb with hb|hb
    · change (c:ℝ) ≤ _
      rw [hb,Nat.cast_zero]
      exact mul_nonneg hd.le (Trim.start_nn _ _)
    obtain ⟨s,hs,hs'⟩ := h.decode hc (mem_filter.mp hb).1
    have hl : s < t := by
      apply (mul_lt_mul_iff_right₀ hd).mp
      rw [hs',he]
      exact_mod_cast (mem_filter.mp hb).2
    exact hs'.symm.trans_le (mul_le_mul_of_nonneg_left (Trim.le_start hs hl) hd.le)

theorem Fits.width (hc : Cut path x) {p : Trim.Portion path T.key x} {q : T.Label}
    (hp : q.1 = p.1) (he : (T.d:ℝ) * p.2.val = q.2.val) :
    (T.d:ℝ) * Trim.size p = T.width q := by
  have hd : (0:ℝ) < T.d := by exact_mod_cast T.positive
  have hs := h.previous hc p.2.property he
  rw [congrArg T.previous hp.symm] at hs
  have ht := mul_lt_mul_of_pos_left (Trim.start_lt (Trim.ends path T.key x p.1) (Trim.ends_pos p.2.property)) hd
  rw [hs,he] at ht
  have hu : T.previous q.1 q.2.val ≤ q.2.val := by exact_mod_cast ht.le
  rw [Trim.size,Trim.width,mul_sub,TrimData.width,Nat.cast_sub hu,he,hs]

theorem Fits.seen {p : Trim.Portion path T.key x} {q : T.Label}
    (hp : q.1 = p.1) (he : (T.d:ℝ)*p.2.val = q.2.val) (e : E) :
    T.seen q e = true ↔ Trim.retained e p := by
  have hd : (0:ℝ) < T.d := by exact_mod_cast T.positive
  rw [TrimData.seen,decide_eq_true_eq,Trim.retained,← mul_le_mul_iff_right₀ hd,he,h.keep]
  rw [← Nat.cast_le (α := ℝ),congrArg (T.keep e) hp]
end

#print axioms Fits.matches
#print axioms Fits.width
#print axioms Fits.seen
end WTAP.Time.TrimData
