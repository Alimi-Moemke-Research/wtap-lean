module

public import Uniform.Frontier.RealOrdersShared
public import Uniform.Frontier.RealRepair

@[expose] public section


/-!
Update the original law using the shared 24-bin distribution.
-/
namespace WTAP.Orders

noncomputable section
open Finset
open scoped Classical
variable {L C E : Type} [Fintype L] [Fintype C]

/-! ## Moving from a local law to the distribution on the input links

A local portion c buys one original link label c. Several local portions
may buy the same original link, which is inserted only once. -/

def combine (label : C → L) (u : Finset L × Finset C) : Finset L :=
  u.1 ∪ u.2.image label

def update (D : Local.Law (Finset L × Finset C)) (label : C → L) : Law L where
  p t := ∑ i, if combine label (D.out i) = t then D.mass i else 0
  nonneg _ := sum_nonneg fun i _ => by split <;> first | exact D.nonneg i | exact le_rfl
  total := by rw [sum_comm]; simp [D.total]

omit [Fintype C] in
theorem update_expect (D : Local.Law (Finset L × Finset C)) (label : C → L)
    (φ : Finset L → ℝ) :
    (∑ t, (update D label).p t * φ t) = D.avg (fun u => φ (combine label u)) := by
  simp only [update, sum_mul, Local.Law.avg]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp [ite_mul]

/-- The mass assigned to each original state is unchanged. -/
def Preserves (D : Local.Law (Finset L × Finset C)) (old : Law L) : Prop :=
  ∀ φ : Finset L → ℝ, D.avg (fun u => φ u.1) = ∑ o, old.p o * φ o

omit [Fintype C] in
private theorem preserve_positive
    {D : Local.Law (Finset L × Finset C)} {old : Law L}
    (hD : Preserves D old) (i : D.ι) (hi : 0 < D.mass i) : 0 < old.p (D.out i).1 := by
  let s := (D.out i).1
  let φ := fun t => if t = s then (1:ℝ) else 0
  have hv : D.avg (fun u => φ u.1) = old.p s := by
    rw [hD φ]
    simp [φ, mul_ite]
  change 0 < old.p s
  rw [← hv]
  unfold Local.Law.avg
  exact lt_of_lt_of_le (b := D.mass i * φ (D.out i).1)
    (by simpa [φ, s] using hi)
    (single_le_sum (f := fun j => D.mass j * φ (D.out j).1)
      (fun j _ => mul_nonneg (D.nonneg j) (by unfold φ; split <;> norm_num)) (mem_univ i))

omit [Fintype C] in
theorem update_possible {D : Local.Law (Finset L × Finset C)} {old : Law L}
    (hD : Preserves D old) (label : C → L) (t : Finset L) (ht : 0 < (update D label).p t) :
    ∃ s r, 0 < old.p s ∧ t = s ∪ (r : Finset C).image label := by
  have he : ∃ i, 0 < D.mass i ∧ combine label (D.out i) = t := by
    by_contra hn
    apply not_le.mpr ht
    unfold update
    dsimp only
    apply sum_nonpos
    intro i _
    split
    · next h => exact le_of_not_gt (fun hm => hn ⟨i, hm, h⟩)
    · exact le_rfl
  obtain ⟨i, hi, hit⟩ := he
  exact ⟨_, (D.out i).2, preserve_positive hD i hi, hit.symm⟩

theorem update_marg {D : Local.Law (Finset L × Finset C)} {old : Law L}
    (hD : Preserves D old) (label : C → L) {x : C → ℝ} {g : ℝ}
    (hb : ∀ c, D.prob (fun u => c ∈ u.2) ≤ g * x c) (l : L) :
    (update D label).marg l - old.marg l ≤
      ∑ c ∈ univ.filter (fun c => label c = l), g * x c := by
  let S := univ.filter (fun c => label c = l)
  have he : (update D label).marg l = D.avg (fun u => Local.bit (l ∈ combine label u)) := by
    have hh := update_expect D label (fun t => Local.bit (l ∈ t))
    refine Eq.trans ?_ hh
    simp [Law.marg, Local.bit, mul_ite]
  have ho : old.marg l = D.avg (fun u => Local.bit (l ∈ u.1)) := by
    rw [hD (fun t => Local.bit (l ∈ t))]
    simp [Law.marg, Local.bit, mul_ite]
  have hs : D.avg (fun u => ∑ c ∈ S, Local.bit (c ∈ u.2)) ≤ ∑ c ∈ S, g * x c := by
    unfold Local.Law.avg
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun c _ => hb c
  rw [he, ho, sub_le_iff_le_add, add_comm _ (D.avg _)]
  refine le_trans ?_ (add_le_add le_rfl hs)
  rw [← Local.Law.avg_add]
  apply D.avg_mono
  intro i
  let u := D.out i
  have hnon : 0 ≤ ∑ c ∈ S, Local.bit (c ∈ u.2) := sum_nonneg fun _ _ => Local.bit_nonneg _
  by_cases h : l ∈ combine label u
  · rw [Local.bit_of_true h]
    rcases mem_union.mp h with hl | hl
    · rw [Local.bit_of_true hl]
      exact le_add_of_nonneg_right hnon
    · obtain ⟨c, hc, hcl⟩ := mem_image.mp hl
      have hcs : c ∈ S := mem_filter.mpr ⟨mem_univ _, hcl⟩
      have hc' := single_le_sum (f := fun j => Local.bit (j ∈ u.2))
        (fun _ _ => Local.bit_nonneg _) hcs
      rw [Local.bit_of_true hc] at hc'
      exact le_trans hc' (le_add_of_nonneg_left (Local.bit_nonneg _))
  · rw [Local.bit_of_false h]
    exact add_nonneg (Local.bit_nonneg _) hnon

/-- Use only old states of positive mass to define the missing prefix. -/
abbrev missing (old : Law L) (path : L → Finset E) (e : E) := absent old path e

theorem missing_total (old : Law L) (path : L → Finset E) (e : E) :
    (∑ o ∈ missing old path e, old.p o) = old.miss path e := by
  rw [missing, absent, sum_filter, Law.miss]
  apply sum_congr rfl
  intro o _
  rcases (old.nonneg o).eq_or_lt with he | hp
  · simp [← he]
  · by_cases hh : covered path o e <;> simp [hp, hh]

omit [Fintype C] in
theorem update_miss {D : Local.Law (Finset L × Finset C)} {old : Law L}
    (hD : Preserves D old) (label : C → L) (path : L → Finset E)
    {paths : C → Finset E} (hsub : ∀ c, paths c ⊆ path (label c)) (e : E) :
    (update D label).miss path e +
      D.prob (fun u => u.1 ∈ missing old path e ∧ Local.Hits paths u.2 e)
    ≤ old.miss path e := by
  let f := fun t => if covered path t e then (0 : ℝ) else 1
  have he : (update D label).miss path e = D.avg (fun u => f (combine label u)) := by
    refine Eq.trans ?_ (update_expect D label f)
    simp [Law.miss, f, mul_ite]
  have ho : old.miss path e = D.avg (fun u => f u.1) := by
    rw [hD f]
    simp [Law.miss, f, mul_ite]
  rw [he, ho, Local.Law.prob, ← Local.Law.avg_add]
  apply D.avg_mono
  intro i
  let u := D.out i
  by_cases ho : covered path u.1 e
  · have hn : covered path (combine label u) e := by
      obtain ⟨l, hl, hle⟩ := ho
      exact ⟨l, mem_union_left _ hl, hle⟩
    have hm : u.1 ∉ missing old path e :=
      fun h => (mem_filter.mp h).2.2 ho
    change f (combine label u) + Local.bit (u.1 ∈ _ ∧ _) ≤ f u.1
    simp [f, ho, hn, hm]
  · change f (combine label u) + Local.bit (u.1 ∈ _ ∧ Local.Hits paths u.2 e) ≤ f u.1
    by_cases h : u.1 ∈ missing old path e ∧ Local.Hits paths u.2 e
    · obtain ⟨c, hc, hce⟩ := h.2
      have hn : covered path (combine label u) e :=
        ⟨label c, mem_union_right _ (mem_image_of_mem label hc), hsub c hce⟩
      rw [Local.bit_of_true h]
      simp [f, ho, hn]
    · rw [Local.bit_of_false h, add_zero]
      unfold f
      rw [ite_eq_right ho]
      split <;> norm_num


/-- The shared step for the 24-bin profiles. The update is on the original
links, so its marginal and deficit estimates can be used without expanding
any link into several labels in the instance. The third conclusion
describes the possible supports, for use in subsequent stages. -/
theorem step24_ranked [Fintype E] [DecidableEq E]
    (old : Law L) (label : C → L) (path : L → Finset E)
    (paths : C → Finset E) (hsub : ∀ c, paths c ⊆ path (label c))
    (hI : Local.OddIntegral (Local.augment paths))
    {x : C → ℝ} (hx : ∀ c, 0 ≤ x c)
    {k₁ k₂ : C → Finset L → ℕ}
    (hk₁ : ∀ c, Function.Injective (k₁ c)) (hk₂ : ∀ c, Function.Injective (k₂ c))
    {w v : C → ℕ → ℝ} (hw : ∀ c j, j < 24 → 0 ≤ w c j)
    (hv : ∀ c j, j < 24 → w c j = v c (23-j)) {g : ℝ}
    (hbudget : ∀ c, (∑ j ∈ range 24, w c j) / 24 ≤ g)
    {b : E → C → ℝ} (hb : ∀ e c, 0 ≤ b e c)
    (hbx : ∀ e c, b e c ≤ if e ∈ paths c then x c else 0)
    {G : E → ℝ} (hzero : ∀ e, (∑ c, b e c) = 0 → G e ≤ 0)
    (hG : ∀ e c, 0 < b e c →
      (Initial (k₁ c) (missing old path e) ∧
        G e ≤ Cert.gain (w c) (∑ t, b e t) (old.miss path e)) ∨
      (Initial (k₂ c) (missing old path e) ∧
        G e ≤ Cert.gain (v c) (∑ t, b e t) (old.miss path e))) :
    ∃ new : Law L,
      (∀ l, new.marg l - old.marg l ≤
        ∑ c ∈ univ.filter (fun c => label c = l), g * x c) ∧
      (∀ e, new.miss path e ≤ old.miss path e - G e) ∧
      (∀ t, 0 < new.p t → ∃ s r, 0 < old.p s ∧ t = s ∪ (r : Finset C).image label) := by
  let p₁ := fun (_ : C) (i : Fin 24) => i.val
  let p₂ := fun (_ : C) (i : Fin 24) => i.rev.val
  have hp₁ : ∀ c, Function.Injective (p₁ c) := fun _ => Fin.val_injective
  have hp₂ : ∀ c, Function.Injective (p₂ c) :=
    fun _ => Fin.val_injective.comp Fin.rev_involutive.injective
  have hr : ∀ c i j, p₂ c i < p₂ c j ↔ p₁ c j < p₁ c i := by
    intro c i j
    simp only [p₁, p₂, Fin.val_rev]
    omega
  let m := fun (_ : C) (_ : Fin 24) => (1:ℝ)/24
  let W := fun (c : C) (i : Fin 24) => w c i.val
  have htt : ∀ c, ∑ i, m c i = 1 := by intro c; norm_num [m]
  obtain ⟨D, hold, hpay, hgain⟩ :=
    sharedChoice paths hI hx old.nonneg old.total hk₁ hk₂ hp₁ hp₂ hr (w := W)
      (fun c i => by norm_num [m]) htt (fun c i => hw c i.val i.isLt)
      (fun c => (mean24 (w c)).le.trans (hbudget c))
  refine ⟨update D label, update_marg hold label hpay, ?_, update_possible hold label⟩
  intro e
  apply le_sub_iff_add_le.mpr
  refine le_trans (add_le_add le_rfl ?_) (update_miss hold label path hsub e)
  refine hgain e (missing old path e) (b e) (G e) (hb e) (hbx e) (hzero e) ?_
  intro c hc
  rw [missing_total]
  rcases hG e c hc with ⟨h, hg⟩ | ⟨h, hg⟩
  · exact Or.inl ⟨h, hg.trans (gain24_forward (w c) _ _).symm.le⟩
  · exact Or.inr ⟨h, hg.trans (gain24_reverse (w c) (v c) (hv c) _ _).symm.le⟩

end
end WTAP.Orders

namespace WTAP.Orders

noncomputable section
open Finset
open scoped Classical
variable {L C E B : Type} [Fintype L] [Fintype C]

theorem enlarged_support {old new : Law L} {allowed : Finset L}
    (hused : Uses old allowed) (label : C → L)
    (h : ∀ t, 0 < new.p t → ∃ s r, 0 < old.p s ∧ t = s ∪ (r : Finset C).image label) :
    Uses new (allowed ∪ univ.image label) := by
  intro t ht
  obtain ⟨s,r,hs,rfl⟩ := h t ht
  exact union_subset_union (hused s hs) (image_mono label (subset_univ r))

/-- The strong shared choice with priority orders constructed from the
nestedness of the old coverage sets. Only the participating arms matter. -/
theorem step24 [Fintype E] [DecidableEq E]
    {old : Law L} {allowed : Finset L} (hused : Uses old allowed)
    (label : C → L) (path : L → Finset E)
    (paths : C → Finset E) (hsub : ∀ c, paths c ⊆ path (label c))
    (hI : Local.OddIntegral (Local.augment paths))
    {x : C → ℝ} (hx : ∀ c, 0 ≤ x c)
    {arm₁ arm₂ : C → Finset E}
    (h₁ : ∀ c, Nested path allowed (arm₁ c))
    (h₂ : ∀ c, Nested path allowed (arm₂ c))
    {w v : C → ℕ → ℝ} (hw : ∀ c j, j < 24 → 0 ≤ w c j)
    (hv : ∀ c j, j < 24 → w c j = v c (23-j)) {g : ℝ}
    (hbudget : ∀ c, (∑ j ∈ range 24, w c j) / 24 ≤ g)
    {b : E → C → ℝ} (hb : ∀ e c, 0 ≤ b e c)
    (hbx : ∀ e c, b e c ≤ if e ∈ paths c then x c else 0)
    {G : E → ℝ} (hzero : ∀ e, (∑ c, b e c) = 0 → G e ≤ 0)
    (hG : ∀ e c, 0 < b e c →
      (e ∈ arm₁ c ∧ G e ≤ Cert.gain (w c) (∑ t, b e t) (old.miss path e)) ∨
      (e ∈ arm₂ c ∧ G e ≤ Cert.gain (v c) (∑ t, b e t) (old.miss path e))) :
    ∃ new : Law L, Uses new (allowed ∪ univ.image label) ∧
      (∀ l, new.marg l - old.marg l ≤
        ∑ c ∈ univ.filter (fun c => label c = l), g * x c) ∧
      (∀ e, new.miss path e ≤ old.miss path e - G e) := by
  choose k₁ hk₁ hfirst using fun c => priority_order hused (h₁ c)
  choose k₂ hk₂ hlast using fun c => priority_order hused (h₂ c)
  obtain ⟨new,hm,hd,hp⟩ :=
    step24_ranked old label path paths hsub hI hx hk₁ hk₂ hw hv hbudget hb hbx hzero (by
      intro e c hc
      rcases hG e c hc with ⟨h, hg⟩ | ⟨h, hg⟩
      · exact Or.inl ⟨hfirst c e h, hg⟩
      · exact Or.inr ⟨hlast c e h, hg⟩)
  exact ⟨new, enlarged_support hused label hp, hm, hd⟩


#print axioms step24_ranked
#print axioms step24
end
end WTAP.Orders
