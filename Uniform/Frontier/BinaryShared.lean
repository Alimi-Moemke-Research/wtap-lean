module

public import Uniform.Frontier.BinaryApex
public import Uniform.Frontier.RealOrders
public import Uniform.Frontier.RealJointCore
public import Uniform.Frontier.RealBatch

@[expose] public section


/-! # Direct sharing from conditional offers

Each fresh label has a nonnegative offer on each atom of the old law.
Use the binary-apex rounding theorem once per atom. No independence
across labels or assumptions about other atoms are needed.
-/

noncomputable section
namespace WTAP.Local.Binary
open Finset
open scoped Classical
variable {Ω E I : Type} [Fintype I] [DecidableEq E]

/-- Offers per unit of link mass. The clipping threshold uses the total
fresh mass on the full paths, before any trimming on this edge. -/
structure Offers [Fintype Ω] (P : I → Finset E) (x : I → ℝ)
    (p : Ω → ℝ) (miss : E → Finset Ω) (z : I → Ω → ℝ) (g : ℝ) (δ : E → ℝ) : Prop where
  nonneg : ∀ i o, 0 ≤ z i o
  budget : ∀ i, ∑ o, p o * z i o ≤ g
  zero : ∀ e, load P x e = 0 → δ e ≤ 0
  drop : ∀ e, 0 < load P x e → ∀ i, e ∈ P i →
    δ e / load P x e ≤ ∑ o ∈ miss e, p o * min (z i o) (1 / load P x e)

private theorem load_row (P : I → Finset E) (x : I → ℝ) (e : E) :
    ∑ i ∈ row P e, x i = load P x e := by
  rw [row, sum_filter, load]

/-- A convex combination of clipped offers is no larger than
the capped load. Only positivity of the row mass is required. -/
private theorem clip_bound (P : I → Finset E) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (e : E) (ha : 0 < load P x e) (z : I → ℝ) :
    ∑ i ∈ row P e, x i * min (z i) (1 / load P x e) ≤
      min (load P (fun i => x i * z i) e) 1 := by
  apply le_min
  · rw [← load_row P (fun i => x i * z i) e]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hx i)
  · calc
      _ ≤ ∑ i ∈ row P e, x i * (1 / load P x e) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hx i)
      _ = 1 := by rw [← sum_mul, load_row, mul_one_div, div_self ha.ne']

variable [Fintype Ω]

theorem Offers.gain {P : I → Finset E} {x : I → ℝ}
    {p : Ω → ℝ} {miss : E → Finset Ω} {z : I → Ω → ℝ} {g : ℝ} {δ : E → ℝ}
    (h : Offers P x p miss z g δ) (hx : ∀ i, 0 ≤ x i) (hp : ∀ o, 0 ≤ p o)
    (e : E) :
    δ e ≤ ∑ o ∈ miss e, p o * min (load P (fun i => x i * z i o) e) 1 := by
  rcases (load_nonneg P hx e).eq_or_lt with he | ha
  · refine (h.zero e he.symm).trans (sum_nonneg fun o _ => mul_nonneg (hp o) ?_)
    exact le_min (load_nonneg P (fun i => mul_nonneg (hx i) (h.nonneg i o)) e) zero_le_one
  calc
    δ e = ∑ i ∈ row P e, x i * (δ e / load P x e) := by
      rw [← sum_mul, load_row, mul_div_cancel₀ _ ha.ne']
    _ ≤ ∑ i ∈ row P e, x i * ∑ o ∈ miss e,
          p o * min (z i o) (1 / load P x e) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h.drop e ha i (mem_filter.mp hi).2) (hx i)
    _ = ∑ o ∈ miss e, p o * ∑ i ∈ row P e, x i * min (z i o) (1 / load P x e) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun o _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ _ := sum_le_sum fun o _ =>
      mul_le_mul_of_nonneg_left (clip_bound P hx e ha (fun i => z i o)) (hp o)

private def mixture {X : Type} (z : Ω → ℝ) (hz : ∀ o, 0 ≤ z o) (ht : ∑ o, z o = 1)
    (F : Ω → WTAP.Local.Law X) : WTAP.Local.Law X where
  ι := Σ o, (F o).ι
  mass i := z i.1 * (F i.1).mass i.2
  out i := (F i.1).out i.2
  nonneg i := mul_nonneg (hz _) ((F i.1).nonneg _)
  total := by
    rw [Fintype.sum_sigma]
    simp only [← mul_sum, WTAP.Local.Law.total, mul_one, ht]

private theorem mixture_avg {X : Type} (z : Ω → ℝ) (hz : ∀ o, 0 ≤ z o) (ht : ∑ o, z o = 1)
    (F : Ω → WTAP.Local.Law X) (φ : X → ℝ) :
    (mixture z hz ht F).avg φ = ∑ o, z o * (F o).avg φ := by
  unfold WTAP.Local.Law.avg mixture
  dsimp only
  rw [Fintype.sum_sigma]
  simp only [mul_assoc, mul_sum]

variable [Fintype E] {n : ℕ} {L : Type} {T : Price.Tree (Fin n) E}
open Geometry

/-- One conditional purchase per old atom realizes all edge drops
and obeys all label budgets simultaneously. -/
theorem sharedChoice (v : Fin n) (A : Price.Arms T L) (label : I → L)
    (hv : ∀ i, A.birth (label i) = v)
    (hdeg : (univ.filter fun e => T.src e = v).card ≤ 2)
    {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    {p : Ω → ℝ} (hp : ∀ o, 0 ≤ p o) (ht : ∑ o, p o = 1)
    {miss : E → Finset Ω} {z : I → Ω → ℝ} {g : ℝ} {δ : E → ℝ}
    (h : Offers (path A ∘ label) x p miss z g δ) :
    ∃ D : Law (Ω × Finset I),
      (∀ φ : Ω → ℝ, D.avg (fun u => φ u.1) = ∑ o, p o * φ o) ∧
      (∀ i, D.prob (fun u => i ∈ u.2) ≤ g * x i) ∧
      ∀ e, δ e ≤ D.prob (fun u => u.1 ∈ miss e ∧ Hits (path A ∘ label) u.2 e) := by
  let y (o : Ω) (i : I) := x i * z i o
  have hy : ∀ o i, 0 ≤ y o i := fun o i => mul_nonneg (hx i) (h.nonneg i o)
  choose F hf hhit using fun o => binary_apex v A label hv hdeg (hy o)
  let G := fun o => (F o).map (fun S => (o, S))
  refine ⟨mixture p hp ht G, ?_, ?_, ?_⟩
  · intro φ
    rw [mixture_avg]
    simp only [G, Law.avg_map, Law.avg_const]
  · intro i
    rw [Law.prob, mixture_avg]
    calc
      _ ≤ ∑ o, p o * y o i := sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hf o i) (hp o)
      _ = (∑ o, p o * z i o) * x i := by
        rw [sum_mul]
        exact sum_congr rfl fun o _ => by unfold y; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h.budget i) (hx i)
  · intro e
    rw [Law.prob, mixture_avg]
    rw [← sum_subset (subset_univ (miss e)) (by
      intro o _ ho
      simp [G,ho])]
    refine (h.gain hx hp e).trans (sum_le_sum fun o ho =>
      mul_le_mul_of_nonneg_left ?_ (hp o))
    simpa only [G, Law.avg_map, ho, true_and, Law.prob] using hhit o e

variable [Fintype L]

/-- Apply the shared law to the original labels, keeping the previous
purchases and inserting each fresh label at most once. -/
theorem update (v : Fin n) (A : Price.Arms T L) (label : I → L)
    (hv : ∀ i, A.birth (label i) = v)
    (hdeg : (univ.filter fun e => T.src e = v).card ≤ 2)
    {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    {old : WTAP.Law L} {allowed : Finset L} (hused : Uses old allowed)
    {z : I → Finset L → ℝ} {g : ℝ} {δ : E → ℝ}
    (h : Offers (path A ∘ label) x old.p (Orders.missing old (path A)) z g δ) :
    ∃ new : WTAP.Law L, Uses new (allowed ∪ univ.image label) ∧
      (∀ l, new.marg l - old.marg l ≤
        ∑ i ∈ univ.filter (fun i => label i = l), g * x i) ∧
      (∀ e, new.miss (path A) e ≤ old.miss (path A) e) ∧
      ∀ e, new.miss (path A) e ≤ old.miss (path A) e - δ e := by
  obtain ⟨D, hold, hpay, hgain⟩ := sharedChoice v A label hv hdeg hx old.nonneg old.total h
  have dec (e : E) := Orders.update_miss (D := D) (old := old) hold label (path A)
    (paths := path A ∘ label) (fun _ => Subset.rfl) e
  refine ⟨Orders.update D label, Orders.enlarged_support hused label
    (Orders.update_possible hold label), Orders.update_marg hold label hpay, ?_, ?_⟩
  · intro e
    exact (le_add_of_nonneg_right (D.prob_nonneg _)).trans (dec e)
  · intro e
    exact le_sub_iff_add_le.mpr ((add_le_add le_rfl (hgain e)).trans (dec e))

/-- Interface to the existing repair and rounding code. A conditional
offer construction may be chosen separately for every current law. -/
theorem sharedStep (v : Fin n) (A : Price.Arms T L)
    (hdeg : (univ.filter fun e => T.src e = v).card ≤ 2)
    {x : L → ℝ} (hx : ∀ l, 0 ≤ x l)
    {g : ℝ} {G : E → ℕ → ℝ → ℝ}
    (hoff : ∀ old : WTAP.Law L, Uses old (Joint.allow A.birth v.val) →
      ∃ z : Joint.Fresh A.birth v → Finset L → ℝ,
        Offers (Joint.paths (path A) A.birth v) (fun i => x i.val)
          old.p (Orders.missing old (path A)) z g
          (fun e => G e v.val (old.miss (path A) e))) :
    SharedStep (path A) (Joint.allow A.birth) (Joint.J A.birth x g) G v.val := by
  intro old hused
  obtain ⟨z, hz⟩ := hoff old hused
  obtain ⟨new,hu,hm,ho,hd⟩ :=
    update v A (fun i : Joint.Fresh A.birth v => i.val)
      (fun i => i.property) hdeg (x := fun i => x i.val) (fun i => hx i.val)
      hused (z := z) (δ := fun e => G e v.val (old.miss (path A) e)) hz
  refine ⟨new, by rw [Joint.allow_succ]; exact hu, ?_, ho, hd⟩
  exact fun l => (hm l).trans (Joint.cost A.birth x g v l).le

#print axioms sharedChoice
#print axioms update
#print axioms sharedStep

end WTAP.Local.Binary
end

