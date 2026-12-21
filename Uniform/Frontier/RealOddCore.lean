module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Simultaneous coverage at one apex

The columns are labelled finite sets of edges. For the application, each column is
a path in a tree. We index an odd cut by its set of tree edges. A path crosses a cut
if and only if its intersection with the cut has odd cardinality.

The external polyhedral input is the explicit predicate `OddIntegral`. The completion
by temporary links and the projection back to a random subset are proved here.
-/

noncomputable section

namespace WTAP.Local

open Finset
open scoped Classical

/-- A finite mixture. Its atoms can have different indices with the same value. -/
structure Law (X : Type) where
  ι : Type
  [idx : Fintype ι]
  mass : ι → ℝ
  out : ι → X
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

attribute [instance] Law.idx

def bit (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem bit_of_true {p : Prop} (hp : p) : bit p = 1 := ite_eq_left hp
@[simp] theorem bit_of_false {p : Prop} (hp : ¬p) : bit p = 0 := ite_eq_right hp

theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num
theorem bit_le_one (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> norm_num

namespace Law

variable {X Y : Type}

def avg (D : Law X) (f : X → ℝ) : ℝ := ∑ i, D.mass i * f (D.out i)

def prob (D : Law X) (A : X → Prop) : ℝ := D.avg fun x => bit (A x)

theorem avg_mono (D : Law X) {f g : X → ℝ}
    (h : ∀ i, f (D.out i) ≤ g (D.out i)) : D.avg f ≤ D.avg g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (D.nonneg i)

@[simp] theorem avg_const (D : Law X) (c : ℝ) : D.avg (fun _ => c) = c := by
  simp [avg, ← sum_mul, D.total]

theorem avg_add (D : Law X) (f g : X → ℝ) :
    D.avg (fun x => f x + g x) = D.avg f + D.avg g := by
  simp [avg, mul_add, sum_add_distrib]

theorem prob_nonneg (D : Law X) (A : X → Prop) : 0 ≤ D.prob A := by
  unfold prob
  exact (D.avg_const 0).symm.le.trans (D.avg_mono fun _ => bit_nonneg _)

theorem prob_le_one (D : Law X) (A : X → Prop) : D.prob A ≤ 1 := by
  unfold prob
  exact (D.avg_mono (g := fun _ => 1) fun _ => bit_le_one _).trans (D.avg_const 1).le

def map (D : Law X) (g : X → Y) : Law Y where
  ι := D.ι
  mass := D.mass
  out i := g (D.out i)
  nonneg := D.nonneg
  total := D.total

@[simp] theorem avg_map (D : Law X) (g : X → Y) (f : Y → ℝ) :
    (D.map g).avg f = D.avg (fun x => f (g x)) := rfl

@[simp] theorem prob_map (D : Law X) (g : X → Y) (A : Y → Prop) :
    (D.map g).prob A = D.prob (fun x => A (g x)) := rfl

end Law

/-- The universal lower bound on the chance of hitting a row. -/
def response (t : ℝ) := min t (min (1 / 3 + t / 2) 1)

theorem response_le_input (t : ℝ) : response t ≤ t := min_le_left _ _
theorem response_le_middle (t : ℝ) : response t ≤ 1 / 3 + t / 2 :=
  (min_le_right _ _).trans (min_le_left _ _)
theorem response_le_one (t : ℝ) : response t ≤ 1 :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem response_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ response t := by
  unfold response
  exact le_min ht (le_min (by positivity) zero_le_one)

theorem response_mono : Monotone response := by
  intro t u h
  exact min_le_min h (min_le_min (by linarith) le_rfl)

theorem response_small {t : ℝ} (ht : t ≤ 2 / 3) : response t = t := by
  exact min_eq_left (le_min (by linarith) (by linarith))

variable {E L : Type} [DecidableEq E]

/-- At least one of the selected labels covers the edge. -/
def Hits (P : L → Finset E) (S : Finset L) (e : E) : Prop :=
  ∃ l, l ∈ S ∧ e ∈ P l

variable [Fintype L]

/-- The support of an integer cover, ignoring multiplicity. -/
def supp (z : L → ℕ) : Finset L := univ.filter (fun l => 0 < z l)

@[simp] theorem mem_supp {z : L → ℕ} {l : L} : l ∈ supp z ↔ 0 < z l := by simp [supp]

/-- Path load, using the full paths of the original labelled links. -/
def load (P : L → Finset E) (x : L → ℝ) (e : E) : ℝ :=
  ∑ l, if e ∈ P l then x l else 0

/-- The total weight of paths that cross the boundary. -/
def crossing (P : L → Finset E) (x : L → ℝ) (B : Finset E) : ℝ :=
  ∑ l, if Odd ((P l ∩ B).card) then x l else 0

structure OddFeasible (P : L → Finset E) (x : L → ℝ) : Prop where
  nonneg : ∀ l, 0 ≤ x l
  cover : ∀ e, 1 ≤ load P x e
  odd : ∀ B : Finset E, Odd B.card →
    1 ≤ crossing P x B + ∑ e ∈ B, (load P x e - 1)

/-- The unbounded odd-cut integrality statement. The random vectors have natural
    coordinates and every realization is a cover. There is no upper box restriction. -/
def OddIntegral (P : L → Finset E) : Prop :=
  ∀ x : L → ℝ, OddFeasible P x → ∃ D : Law (L → ℕ),
    (∀ i e, Hits P (supp (D.out i)) e) ∧ ∀ l, D.avg (fun z => (z l : ℝ)) = x l

theorem crossing_nonneg (P : L → Finset E) {x : L → ℝ} (hx : ∀ l, 0 ≤ x l)
    (B : Finset E) : 0 ≤ crossing P x B := by
  unfold crossing
  exact sum_nonneg fun l _ => by split <;> simp [hx]

theorem load_nonneg (P : L → Finset E) {x : L → ℝ} (hx : ∀ l, 0 ≤ x l)
    (e : E) : 0 ≤ load P x e := by
  unfold load
  exact sum_nonneg fun l _ => by split <;> simp [hx]

theorem crossing_singleton (P : L → Finset E) (x : L → ℝ) (e : E) :
    crossing P x {e} = load P x e := by
  unfold crossing load
  apply sum_congr rfl
  intro l _
  by_cases h : e ∈ P l
  · simp [h]
  · simp [inter_singleton_of_notMem h,h]

/-- For every edge add a new label for the singleton path. The sum type keeps labels
    distinct even if any number of the given links already have this path. -/
def augment (P : L → Finset E) : L ⊕ E → Finset E :=
  Sum.elim P (fun e => {e})

def complete (P : L → Finset E) (y : L → ℝ) : L ⊕ E → ℝ :=
  Sum.elim y (fun e => 1 - response (load P y e))

namespace Law

variable {X : Type}

/-- Finite convex combination of two laws, including the endpoints. -/
def mix (D F : Law X) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : Law X where
  ι := D.ι ⊕ F.ι
  mass := Sum.elim (fun i => (1-p)*D.mass i) (fun j => p*F.mass j)
  out := Sum.elim D.out F.out
  nonneg := by
    rintro (i|j)
    · exact mul_nonneg (sub_nonneg.mpr hp') (D.nonneg i)
    · exact mul_nonneg hp (F.nonneg j)
  total := by
    simp [Fintype.sum_sum_type, ← mul_sum, D.total, F.total]

theorem avg_mix (D F : Law X) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (f : X → ℝ) :
    (D.mix F p hp hp').avg f = (1-p)*D.avg f + p*F.avg f := by
  change (∑ i : D.ι ⊕ F.ι, Sum.elim (fun i => (1-p)*D.mass i) (fun i => p*F.mass i) i *
    f (Sum.elim D.out F.out i)) = _
  rw [Fintype.sum_sum_type]
  simp [avg, mul_assoc, mul_sum]

theorem prob_mix (D F : Law X) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (A : X → Prop) :
    (D.mix F p hp hp').prob A = (1-p)*D.prob A + p*F.prob A :=
  D.avg_mix F p hp hp' _

theorem forall_mix {D F : Law X} {p : ℝ} {hp : 0 ≤ p} {hp' : p ≤ 1} {A : X → Prop}
    (hD : ∀ i, A (D.out i)) (hF : ∀ j, A (F.out j)) :
    ∀ i, A ((D.mix F p hp hp').out i) := by
  rintro (i|j)
  · exact hD i
  · exact hF j

end Law

theorem Law.avg_sum {X I : Type} (D : Law X) (s : Finset I) (f : X → I → ℝ) :
    D.avg (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, D.avg (fun x => f x i) := by
  simp only [Law.avg, mul_sum]
  exact sum_comm

theorem Law.avg_sub {X : Type} (D : Law X) (f g : X → ℝ) :
    D.avg (fun x => f x - g x) = D.avg f - D.avg g := by
  simp [Law.avg, mul_sub, sum_sub_distrib]

namespace Law

variable {X Y : Type}

def point (x : X) : Law X where
  ι := Unit
  mass := fun _ => 1
  out := fun _ => x
  nonneg := fun _ => zero_le_one
  total := by simp

def pair (D : Law X) (F : Law Y) : Law (X × Y) where
  ι := D.ι × F.ι
  mass i := D.mass i.1 * F.mass i.2
  out i := (D.out i.1, F.out i.2)
  nonneg i := mul_nonneg (D.nonneg _) (F.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, F.total, D.total]

theorem avg_pair (D : Law X) (F : Law Y) (f : X → ℝ) (g : Y → ℝ) :
    (D.pair F).avg (fun p => f p.1 * g p.2) = D.avg f * F.avg g := by
  change (∑ i : D.ι × F.ι, D.mass i.1 * F.mass i.2 * (f (D.out i.1) * g (F.out i.2))) = _
  rw [Fintype.sum_prod_type]
  simp only [avg, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

@[simp] theorem prob_pair_left (D : Law X) (F : Law Y) (A : X → Prop) :
    (D.pair F).prob (fun p => A p.1) = D.prob A := by
  simpa [prob] using D.avg_pair F (fun x => bit (A x)) (fun _ => 1)

@[simp] theorem prob_pair_right (D : Law X) (F : Law Y) (A : Y → Prop) :
    (D.pair F).prob (fun p => A p.2) = F.prob A := by
  simpa [prob] using D.avg_pair F (fun _ => 1) (fun y => bit (A y))

end Law

#print axioms Law.avg_pair
end WTAP.Local
