module

public import Uniform.Frontier.RealArmsCore
public import Uniform.Frontier.RealTrimBase

@[expose] public section


/-!
Basic flow and reachability lemmas, incidence and retained mass, and
the common clock used by suffix pricing. From WTAP.Prices and the
tail sum in WTAP.Deficit.
-/
open Finset
noncomputable section
namespace WTAP

def tailSum (n j : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, if j ≤ i then f i else 0

namespace Price

section Suffixes
variable {V E L : Type*} [Fintype V] [LinearOrder V] [Fintype E] [Fintype L]

def suffix (v : V) (x : V → ℝ) := ∑ t, if v ≤ t then x t else 0

def load (M : L → Choice → E → V → ℝ) (a : L → Choice → ℝ) (e : E) (v : V) :=
  ∑ l, ∑ c, a l c * M l c e v

end Suffixes

section Flow
variable {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E]

theorem flow_dot (u : E → V) (b : E → ℝ) (h : V → ℝ) :
    ∑ v, h v * flow u b v = ∑ e, h (u e) * b e := by
  simp only [flow, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp

theorem by_parts (D : Tree V E) (b : E → ℝ) (h : V → ℝ) :
    ∑ e, (h (D.src e) - h (D.dst e)) * b e =
      ∑ v, h v * (flow D.src b v - flow D.dst b v) := by
  simp only [mul_sub, sub_mul, sum_sub_distrib, flow_dot]

theorem along_arm (D : Tree V E) {s t : V} {w : E → ℝ} (ha : arm D s t w)
    (h : V → ℝ) :
    ∑ e, (h (D.src e) - h (D.dst e)) * w e = h s - h t := by
  rw [by_parts D]
  unfold arm at ha
  simp [ha, mul_sub, mul_ite, sum_sub_distrib]

end Flow

section Accounting
variable {V E L : Type*} [Fintype V] [Fintype E] [LinearOrder V]
  {D : Tree V E} (A : Arms D L) [Fintype L]

/-- At time v the keep load is d. The full load bounds from above the
mass a of retained births. -/
def mass (x : L → ℝ) (kind : Bool → Choice) (e : E) (v : V) :=
  ∑ l, x l * (A.M l (kind false) e v + A.M l (kind true) e v)

end Accounting

/-! ## Converting old mass to a feasible charge -/

structure Bonus (f : ℝ → ℝ) (m : ℝ) : Prop where
  zero : f 0 = 0
  nonneg : ∀ s, 0 ≤ s → s ≤ m → 0 ≤ f s
  super : ∀ s t, 0 ≤ s → 0 ≤ t → s+t ≤ m → f s + f t ≤ f (s+t)

theorem Bonus.mono {f : ℝ → ℝ} {m : ℝ} (h : Bonus f m)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ m) : f s ≤ f t := by
  have hn := h.nonneg (t-s) (sub_nonneg.mpr hst) (by linarith)
  have he := h.super s (t-s) hs (sub_nonneg.mpr hst) (by linarith)
  rw [add_sub_cancel] at he
  exact le_trans (le_add_of_nonneg_right hn) he

theorem Bonus.total {f : ℝ → ℝ} {m : ℝ} (h : Bonus f m)
    {I : Type*} (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) (s : Finset I)
    (ht : ∑ i ∈ s, q i ≤ m) :
    ∑ i ∈ s, f (q i) ≤ f (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert i s hi ih =>
    rw [sum_insert hi] at ht
    rw [sum_insert hi, sum_insert hi]
    have hn : 0 ≤ ∑ j ∈ s, q j := sum_nonneg (fun j _ => hq j)
    exact (add_le_add le_rfl (ih (by linarith [hq i]))).trans (h.super _ _ (hq i) hn ht)

section Charges
variable {V E L : Type*} [Fintype V] [Fintype E] [LinearOrder V]

omit [Fintype V] in
theorem flow_nonneg (z : E → V) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) (u : V) :
    0 ≤ flow z x u :=
  sum_nonneg fun _ _ => by split <;> simp [hx]

omit [Fintype V] in
theorem flow_mono (z : E → V) {x y : E → ℝ} (h : ∀ e, x e ≤ y e) (u : V) :
    flow z x u ≤ flow z y u :=
  sum_le_sum fun _ _ => by split <;> simp [h]

omit [Fintype V] in
theorem entering (D : Tree V E) (x : E → ℝ) {u : V} {e : E} (he : D.dst e = u) :
    flow D.dst x u = x e := by
  classical
  subst u
  simp [flow, D.single.eq_iff]

end Charges

section Old
variable {V E L : Type*} [Fintype V] [Fintype E] [LinearOrder V] {D : Tree V E}

omit [Fintype V] in
theorem flow_sum {I : Type*} (z : E → V) (x : I → E → ℝ) (s : Finset I) (u : V) :
    flow z (fun e => ∑ i ∈ s, x i e) u = ∑ i ∈ s, flow z (x i) u := by
  unfold flow
  rw [sum_comm (s := s)]
  apply sum_congr rfl
  intro e _
  by_cases h : z e = u <;> simp [h]

omit [Fintype V] in
theorem flow_scale_add (z : E → V) (x y : E → ℝ) (a : ℝ) (u : V) :
    flow z (fun e => a * (x e + y e)) u = a * (flow z x u + flow z y u) := by
  unfold flow
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases h : z e = u <;> simp [h]

variable (A : Arms D L) [Fintype L]

/-- At each edge only earlier activations on retained arms count. -/
def oldMass (x : L → ℝ) (e : E) (v : V) : ℝ := by
  classical
  exact if Below D v (D.src e) then ∑ t with t < v, mass A x keep e t else 0

theorem old_nonneg (x : L → ℝ) (hx : ∀ l, 0 ≤ x l) (e : E) (v : V) :
    0 ≤ oldMass A x e v := by
  unfold oldMass
  split
  · exact sum_nonneg fun t _ => sum_nonneg fun l _ =>
      mul_nonneg (hx l) (add_nonneg (A.M_nonneg _ _ _ _) (A.M_nonneg _ _ _ _))
  · exact le_rfl

/-- It suffices that each retained path has no source except its own
activation vertex. -/
def Retained {V E L : Type*} [Fintype V] [Fintype E] [LinearOrder V]
    {D : Tree V E} (A : Arms D L) : Prop :=
  ∀ l j t u, u ≠ t → flow D.src (fun e => A.active l j e t) u ≤
    flow D.dst (fun e => A.active l j e t) u

theorem mass_flow (x : L → ℝ) (hx : ∀ l, 0 ≤ x l) (hr : Retained A)
    (t u : V) (hne : u ≠ t) :
    flow D.src (fun e => mass A x keep e t) u ≤
      flow D.dst (fun e => mass A x keep e t) u := by
  let f (l : L) (j : Bool) (e : E) := A.active l j e t
  let g (l : L) (e : E) := x l * (f l false e + f l true e)
  change flow D.src (fun e => ∑ l, g l e) u ≤ flow D.dst (fun e => ∑ l, g l e) u
  rw [flow_sum, flow_sum]
  apply sum_le_sum
  intro l _
  unfold g
  rw [flow_scale_add, flow_scale_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (hr l false t u hne) (hr l true t u hne)) (hx l)

theorem old_flow (x : L → ℝ) (hx : ∀ l, 0 ≤ x l) (hr : Retained A)
    (v u : V) (hne : u ≠ v) :
    flow D.src (fun e => oldMass A x e v) u ≤ flow D.dst (fun e => oldMass A x e v) u := by
  classical
  let S := univ.filter (fun t => t < v)
  let f (t : V) (e : E) := mass A x keep e t
  let b (e : E) := ∑ t ∈ S, f t e
  have replace (z : E → V) (hz : ∀ e, z e = u → Below D v (D.src e)) :
      flow z (fun e => oldMass A x e v) u = flow z b u := by
    apply sum_congr rfl
    intro e _
    by_cases h : z e = u
    · simp [oldMass, h, hz e h, b, S, f]
    · simp [h]
  by_cases hu : Below D v u
  · rw [replace D.src (fun e he => he.symm ▸ hu),
        replace D.dst (fun e he => hu.up hne he)]
    unfold b
    rw [flow_sum, flow_sum]
    apply sum_le_sum
    intro t ht
    have ht' := (mem_filter.mp ht).2
    exact mass_flow A x hx hr t u ((ht'.trans_le hu.le).ne')
  · refine le_trans ?_ (flow_nonneg D.dst _ (fun e => old_nonneg A x hx e v) u)
    apply sum_nonpos
    intro e _
    by_cases h : D.src e = u
    · simp [h, oldMass, hu]
    · simp [h]
end Old


section Scheduling
variable {V E L : Type*} [Fintype V] [Fintype E] [LinearOrder V]
    {D : Tree V E} (A : Arms D L) [Fintype L]

/-- At the vertex itself, all old mass on outgoing edges comes from earlier
activations which crossed its entering edge. -/
theorem entering_unit (x : L → ℝ) (hx : ∀ l, 0 ≤ x l) (hr : Retained A)
    (hu : ∀ e, ∑ t, mass A x keep e t ≤ 1) (v : V) :
    flow D.src (fun e => oldMass A x e v) v ≤ 1 := by
  classical
  let S := univ.filter (fun t => t < v)
  let f (t : V) (e : E) := mass A x keep e t
  let b (e : E) := ∑ t ∈ S, f t e
  have he : flow D.src (fun e => oldMass A x e v) v = flow D.src b v := by
    apply sum_congr rfl
    intro e _
    by_cases h : D.src e = v
    · simp [oldMass, h, Below.self, b, S, f]
    · simp [h]
  rw [he]
  refine le_trans (b := flow D.dst b v) ?_ ?_
  · unfold b
    rw [flow_sum, flow_sum]
    apply sum_le_sum
    intro t ht
    exact mass_flow A x hx hr t v (mem_filter.mp ht).2.ne'
  · by_cases hi : ∃ i, D.dst i = v
    · obtain ⟨i,hi⟩ := hi
      rw [entering _ _ hi]
      refine le_trans ?_ (hu i)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun t _ _ =>
        sum_nonneg fun l _ => mul_nonneg (hx l) (add_nonneg
          (A.M_nonneg _ _ _ _) (A.M_nonneg _ _ _ _)))
    · have h : ∀ i, D.dst i ≠ v := fun i he => hi ⟨i,he⟩
      simp [flow,h]

end Scheduling

/-! ## A common clock for the scheduler and the deficit criterion -/

section Clock
variable {V E L : Type*} [Fintype V] [Fintype E] [LinearOrder V]
    {D : Tree V E}

theorem arm_reachable {s t : V} {w : E → ℝ} (ha : arm D s t w)
    (hw : ∀ e, 0 ≤ w e) {e : E} (h : w e ≠ 0) : Below D s (D.src e) := by
  classical
  suffices ∀ v, ∀ i, D.src i = v → w i ≠ 0 → Below D s v from this _ e rfl h
  intro v
  refine wellFounded_lt.induction (C := fun u => ∀ i, D.src i = u → w i ≠ 0 → Below D s u) v ?_
  · intro v ih i hi hwi
    by_cases hv : s = v
    · exact hv ▸ Below.self
    have how : 0 < flow D.src w v := by
      have hsum := single_le_sum (f := fun a => if D.src a = v then w a else 0)
          (fun a _ => by split; exact hw _; exact le_rfl) (mem_univ i)
      simp only [hi,ite_true] at hsum
      exact ((hw i).lt_of_ne (Ne.symm hwi)).trans_le hsum
    have hin : 0 < flow D.dst w v := by
      have hf := ha v
      rw [ite_eq_right hv] at hf
      split at hf <;> linarith
    have hx : ∃ j, D.dst j = v := by
      by_contra! h
      simp [flow,h] at hin
    obtain ⟨j,hj⟩ := hx
    rw [entering _ _ hj] at hin
    exact hj ▸ Below.down j (ih _ ((D.down j).trans_eq hj) j rfl hin.ne')

theorem full_off (A : Arms D L) [Fintype L] (x : L → ℝ)
    (e : E) (v : V) (h : ¬Below D v (D.src e)) : mass A x full e v = 0 := by
  apply sum_eq_zero
  intro l _
  have hz (j : Bool) : A.M l (full j) e v = 0 := by
    by_cases hv : A.birth l = v
    · have he : A.w l j e = 0 := by
        by_contra hn
        exact h (hv ▸ arm_reachable (A.path l j) (A.w_nonneg l j) hn)
      simp [Arms.M, full, hv, he]
    · simp [Arms.M, full, hv]
  simp [hz]
end Clock

section Connection
variable {n : ℕ} {E L : Type*} [Fintype E] [Fintype L]
    {D : Tree (Fin n) E} (A : Arms D L) (x : L → ℝ)

/-- Embed the price incidence matrix in the natural time coordinates
used for the recursions in Proposition 3.2. -/
def pad (f : Fin n → ℝ) (i : ℕ) := if h : i < n then f ⟨i,h⟩ else 0

@[simp] theorem pad_val (f : Fin n → ℝ) (v : Fin n) : pad f v.val = f v := by
  simp [pad]

theorem tail_reindex (f : ℕ → ℝ) (v : Fin n) :
    tailSum n v.val f = suffix v (fun t => f t.val) := by
  unfold tailSum suffix
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

theorem prefix_q (c : Counts n) (i : ℕ) (hi : i ≤ n) :
    c.q i = ∑ t ∈ range i, c.d t := by
  induction i with
  | zero => simp [c.q0]
  | succ i ih =>
    rw [c.activation i hi, sum_range_succ, ih (by omega)]

theorem old_eq_counts (e : E) (v : Fin n) (c : Counts n)
    (hd : ∀ t : Fin n, c.d t.val = mass A x keep e t)
    (hb : Below D v (D.src e)) :
    oldMass A x e v = c.q v.val := by
  unfold oldMass
  rw [ite_eq_left hb, prefix_q _ _ v.isLt.le]
  have hr : range v.val = (range n).filter (· < v.val) := by
    ext t
    simp only [mem_filter, mem_range]
    omega
  rw [hr, sum_filter, sum_filter, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro t _
  rw [hd]
  rfl

theorem request_eq (e : E) (v : Fin n) (c : Counts n)
    (hd : ∀ t : Fin n, c.d t.val = mass A x keep e t)
    (ha : ∀ t : Fin n, c.a t.val ≤ mass A x full e t)
    (μ : ℝ) (P : ℕ → ℝ → ℝ) (h0 : P v.val 0 = 0) (hn : 0 ≤ P v.val (c.q v.val)) :
    c.request μ P v.val = μ * mass A x keep e v +
      min (μ * c.a v.val) (P v.val (oldMass A x e v)) := by
  unfold Counts.request
  rw [hd v]
  by_cases hv : Below D v (D.src e)
  · rw [old_eq_counts A x e v c hd hv]
  · have hz : c.a v.val = 0 :=
      le_antisymm ((ha v).trans_eq (full_off A x e v hv)) (c.an v.val v.isLt)
    simp [hz, oldMass, hv, h0, min_eq_left hn]

theorem suffix_tail (R B : ℕ → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (h : ∀ v : Fin n, suffix v (fun t => R t.val) - k ≤ suffix v (fun t => B t.val))
    (j : ℕ) (hj : j ≤ n) : tailSum n j (fun t => R t - B t) ≤ k := by
  have he : tailSum n j (fun t => R t - B t) = tailSum n j R - tailSum n j B := by
    unfold tailSum
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    by_cases h : j ≤ t <;> simp [h]
  rw [he]
  rcases hj.eq_or_lt with h'|h'
  · subst j
    have hz (f : ℕ → ℝ) : tailSum n n f = 0 :=
      sum_eq_zero (fun t ht => ite_eq_right (not_le_of_gt (mem_range.mp ht)))
    rwa [hz, hz, sub_zero]
  · let v : Fin n := ⟨j,h'⟩
    change tailSum n v.val R - tailSum n v.val B ≤ k
    rw [tail_reindex,tail_reindex]
    linarith only [h v]

end Connection

#print axioms arm_reachable
#print axioms suffix_tail
#print axioms entering_unit
end Price
end WTAP
end
