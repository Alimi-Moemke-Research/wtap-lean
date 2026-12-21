module

public import Std
public import Cslib.Computability.Encoding.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Defs
public import Run.Optimize
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Sharp.Sound
public import QuarticBound
public import Taper.Result
public import Uniform.Frontier.BinaryQuarter

/-!
# Binary rounding for the weighted tree augmentation Cut LP

The analytic theorem gives a factor of 47/25. The general theorem
takes a scalar certificate independent of the graph and yields a single
distribution with all marginal bounds. The barrier applies to that
certificate family. A second certificate gives the factor 185998001/100000000. Its fixed
integer data and all supporting-line tests are checked in Lean's kernel.
The general table theorems below cover a separate quadratic test.
The final two theorems cover the polynomial-time rounder and the full
approximation algorithm, including infeasibility detection.
-/
@[expose] public section
noncomputable section
namespace TreeAugmentation
open Finset
open scoped Classical

variable {V E L : Type}

/-- Both endpoints of an edge are on the same side of a cut. -/
def same (S : V → Prop) (e : Bool → V) : Prop := S (e false) ↔ S (e true)

/-- A cut has an empty side. -/
def trivialCut (S : V → Prop) : Prop := ∀ u v, S u ↔ S v

/-- Only e may cross this cut among tree edges. -/
def off (T : E → Bool → V) (e : E) (S : V → Prop) : Prop :=
  ∀ f, f ≠ e → same S (T f)

/-- A nonempty connected undirected graph in which every edge is a bridge. -/
def Tree (T : E → Bool → V) : Prop :=
  Nonempty V ∧ (∀ S, (∀ e, same S (T e)) → trivialCut S) ∧
  ∀ e, ∃ S, off T e S ∧ ¬trivialCut S

/-- Purchased links restore connectivity after any single tree edge or
purchased link fails. Distinct labels may have the same endpoints. -/
def Safe (T : E → Bool → V) (ends : L → Bool → V) (A : Finset L) : Prop :=
  (∀ e S, off T e S → (∀ l ∈ A, same S (ends l)) → trivialCut S) ∧
  ∀ i ∈ A, ∀ S, (∀ e, same S (T e)) → (∀ l ∈ A, l ≠ i → same S (ends l)) → trivialCut S

variable [Fintype E] [Fintype L]

/-- The nonnegative Cut LP, with a row for each fundamental tree cut. -/
def Feasible (T : E → Bool → V) (ends : L → Bool → V) (x : L → ℝ) : Prop :=
  (∀ l, 0 ≤ x l) ∧ ∀ e, 1 ≤ ∑ l, if ∃ S, off T e S ∧ ¬same S (ends l) then x l else 0

/-- All edge marginals are bounded in one distribution on safe sets. -/
def Rounds (T : E → Bool → V) (ends : L → Bool → V) (x : L → ℝ) (ρ : ℝ) : Prop :=
  ∃ p : Finset L → ℝ, (∀ A, 0 ≤ p A) ∧ (∑ A, p A) = 1 ∧
    (∀ A, 0 < p A → Safe T ends A) ∧ ∀ l, (∑ A, if l ∈ A then p A else 0) ≤ ρ * x l

/-- A monotone allocation of the shared budget on one side of a fork. -/
def Side (g : ℝ) (W : ℝ → ℝ) : Prop :=
  MonotoneOn W (Set.Icc 0 1) ∧ W 0 = 0 ∧ W 1 ≤ g

/-- The repair bonus is nonnegative and superadditive on the given domain. -/
def Bonus (P : ℝ → ℝ) (m : ℝ) : Prop :=
  P 0 = 0 ∧ (∀ s, 0 ≤ s → s ≤ m → 0 ≤ P s) ∧
    ∀ s t, 0 ≤ s → 0 ≤ t → s+t ≤ m → P s + P t ≤ P (s+t)

/-- One real inequality per activation mass q, cumulative birth mass r
and new batch a. Only the first coordinate of Y changes during this test. -/
def Step (Y : ℝ → ℝ → ℝ) (μ m : ℝ) (W P : ℝ → ℝ) : Prop :=
  ∀ q r a : ℝ, 0 ≤ q → q ≤ m → q ≤ r → 0 < a → r+a ≤ 1 →
    Y r q - Y (r+a) q - min (μ*a) (P q) ≤ a * W (max (Y r q - μ*q) 0)

/-- Scalar hypotheses, independent of all graphs and all cost vectors.
The allocation functions may be chosen separately for every mass pair. -/
def Conditions (g μ k : ℝ) (Y : ℝ → ℝ → ℝ) : Prop :=
  0 ≤ g ∧ 0 ≤ μ ∧ 0 ≤ k ∧
  (∀ q ∈ Set.Icc (0:ℝ) 1, ContinuousOn (fun r => Y r q) (Set.Icc q 1)) ∧
  (∀ q ∈ Set.Icc (0:ℝ) 1, ∀ r ∈ Set.Icc q 1, Y r q ≤ 1) ∧
  (∀ r ∈ Set.Icc (0:ℝ) 1, MonotoneOn (Y r) (Set.Icc 0 r)) ∧
  Y 0 0 = 1 ∧ Y 1 1 ≤ μ-k ∧
  ∀ m n : ℝ, 0 ≤ m → 0 ≤ n → m+n ≤ 1 →
    ∃ W Z P Q : ℝ → ℝ, Side g W ∧ Side g Z ∧ Bonus P m ∧ Bonus Q n ∧
      P m + Q n ≤ k ∧ (∀ t ∈ Set.Icc (0:ℝ) 1, W t + Z (1-t) ≤ g) ∧
      Step Y μ m W P ∧ Step Y μ n Z Q


private theorem useConditions {g μ k : ℝ} {Y : ℝ → ℝ → ℝ} (h : Conditions g μ k Y) :
    WTAP.BinaryEnvelope.Sliced.Certificate g μ k Y := by
  obtain ⟨hg,hm,hk,hc,hu,hmon,hz,he,hf⟩ := h
  refine ⟨hg,hm,hk,hc,hu,hmon,hz,he,?_⟩
  intro m n hm' hn hmn
  obtain ⟨W,Z,P,Q,⟨a,b,c⟩,⟨d,e,f⟩,⟨i,j,k'⟩,⟨l,o,p⟩,t,u,v,w⟩ := hf m n hm' hn hmn
  exact ⟨⟨W,a,b,c⟩,⟨Z,d,e,f⟩,P,Q,⟨i,j,k'⟩,⟨l,o,p⟩,t,u,v,w⟩

private theorem toCut {T : E → Bool → V} {ends : L → Bool → V} {x : L → ℝ}
    (hx : Feasible T ends x) : WTAP.Cut (WTAP.Undirected.path T ends) x := by
  refine ⟨hx.1,fun e => ?_⟩
  refine (hx.2 e).trans (le_of_eq (Finset.sum_congr rfl ?_))
  intro l _
  have eq : e ∈ WTAP.Undirected.path T ends l ↔ ∃ S, off T e S ∧ ¬same S (ends l) :=
    ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨mem_univ _,h⟩⟩
  by_cases h : e ∈ WTAP.Undirected.path T ends l
  · rw [ite_eq_left (eq.mp h),ite_eq_left h]
  · rw [ite_eq_right (mt eq.mpr h),ite_eq_right h]

variable [Fintype V] {T : E → Bool → V} (hT : Tree T) (ends : L → Bool → V)
    {x : L → ℝ} (hx : Feasible T ends x)
include hT hx

/-- Binary rounding gives one distribution that works for all nonnegative costs. -/
theorem binary_rounding {g μ k : ℝ} {Y : ℝ → ℝ → ℝ} (h : Conditions g μ k Y) :
    Rounds T ends x (g + 2*μ) := by
  obtain ⟨D,ha,hm⟩ := (useConditions h).distribution ⟨hT.1,hT.2.1,hT.2.2⟩ ends (toCut hx)
  exact ⟨D.p,D.nonneg,D.total,ha,hm⟩

/-- Unrestricted marginals on the original tree, with a fixed rational factor. -/
theorem compact_rounding : Rounds T ends x (185998001/100000000) := by
  obtain ⟨D,ha,hm⟩ := WTAP.BinaryExpansion.distribution WTAP.Taper.Result.rounding
    ⟨hT.1,hT.2.1,hT.2.2⟩ ends (toCut hx)
  exact ⟨D.p,D.nonneg,D.total,ha,hm⟩

/-- Unrestricted cost guarantee against any feasible Cut LP vector. -/
theorem compact_gap (c : L → ℝ) (hc : ∀ l, 0 ≤ c l) :
    ∃ A, Safe T ends A ∧ ∑ l ∈ A, c l ≤ (185998001/100000000) * ∑ l, c l * x l := by
  exact WTAP.BinaryExpansion.gap WTAP.Taper.Result.rounding
    ⟨hT.1,hT.2.1,hT.2.2⟩ ends (toCut hx) c hc

/-- A quartic potential gives a concrete bound using only the three standard axioms. -/
theorem analytic_rounding : Rounds T ends x (47/25) := by
  rw [show (47/25:ℝ) = 0.7705 + 2 * 0.55475 by norm_num]
  obtain ⟨D,ha,hm⟩ := WTAP.Quartic.certificate.sliced.distribution
    ⟨hT.1,hT.2.1,hT.2.2⟩ ends (toCut hx)
  exact ⟨D.p,D.nonneg,D.total,ha,hm⟩

/-- The resulting bound on the integer optimum, including zero objectives. -/
theorem analytic_gap (c : L → ℝ) (hc : ∀ l, 0 ≤ c l) :
    ∃ A, Safe T ends A ∧ ∑ l ∈ A, c l ≤ (47/25) * ∑ l, c l * x l := by
  rw [show (47/25:ℝ) = 0.7705 + 2 * 0.55475 by norm_num]
  exact WTAP.Quartic.certificate.sliced.gap ⟨hT.1,hT.2.1,hT.2.2⟩ ends (toCut hx) c hc

/-- Every integer table passing the quadratic tests yields simultaneous
marginal bounds. The table can be chosen independently of the tree. -/
theorem table_rounding (d : WTAP.BinaryEnvelope.Slices)
    (h : WTAP.BinaryEnvelope.Sharp.accept d = true) :
    Rounds T ends x ((d.base.g : ℝ) / d.base.C + 2 * ((d.base.μ : ℝ) / d.base.C)) := by
  obtain ⟨D,ha,hm⟩ := (WTAP.BinaryEnvelope.Sharp.certificate h).distribution
    ⟨hT.1,hT.2.1,hT.2.2⟩ ends (toCut hx)
  exact ⟨D.p,D.nonneg,D.total,ha,hm⟩

/-- The same finite acceptance check suffices for the bound on every
nonnegative objective and every feasible real Cut LP solution. -/
theorem table_gap (d : WTAP.BinaryEnvelope.Slices)
    (h : WTAP.BinaryEnvelope.Sharp.accept d = true) (c : L → ℝ) (hc : ∀ l, 0 ≤ c l) :
    ∃ A, Safe T ends A ∧ ∑ l ∈ A, c l ≤
      ((d.base.g : ℝ) / d.base.C + 2 * ((d.base.μ : ℝ) / d.base.C)) * ∑ l, c l * x l := by
  exact WTAP.BinaryEnvelope.Sharp.gap h ⟨hT.1,hT.2.1,hT.2.2⟩ ends (toCut hx) c hc

omit hT hx in
/-- A limitation on the scalar hypotheses themselves. This places no
lower bound on the actual integrality gap of the Cut LP. -/
theorem strict_barrier {g μ k : ℝ} {Y : ℝ → ℝ → ℝ} (h : Conditions g μ k Y) :
    7/4 < g + 2*μ := by
  exact (useConditions h).quarter

end TreeAugmentation
end

namespace TreeAugmentation

/-! ## Uniform bit complexity

Each of the next two statements fixes one machine before the instance is
quantified. Only a bit string is passed to the machine. The graph and
feasibility hypotheses specify on which encodings we require correctness.
-/
namespace BitModel

/-- On every bit string of length N, both time and work space are bounded
by c (N + 1)^d. The deterministic multitape machine cleans up its work
tapes within the same bounds. -/
def Polynomial (f : List Bool → List Bool) : Prop :=
  ∃ c d : ℕ, Turing.MultiTapeTM.ComputableTidilyInTimeAndSpaceOfLength
    f Cslib.Encoding.encBits Cslib.Encoding.encBits
    (fun N => c * (N + 1) ^ d) (fun N => c * (N + 1) ^ d)

def unary (n : ℕ) := List.replicate n true ++ [false]
def digits (n : ℕ) := n.log2 + 1
def word (k v : ℕ) := List.ofFn (fun j : Fin k => v.testBit j.val)
def field (v : ℕ) := unary (digits v) ++ word (digits v) v

/-- Encode a nonnegative rational by two length-prefixed binary fields. -/
def rational (q : ℚ) := field q.num.natAbs ++ field q.den

def pair {n : ℕ} (a : Bool → Fin n) :=
  word (digits n) (a false).val ++ word (digits n) (a true).val

def join {n : ℕ} (f : Fin n → List Bool) := (List.ofFn f).flatten

/-- Unary counts, then the tree edges, then each link with its rational
label. Endpoints take a fixed number of bits, least significant bit first. -/
def input {n e l : ℕ} (T : Fin e → Bool → Fin n) (links : Fin l → Bool → Fin n)
    (q : Fin l → ℚ) : List Bool :=
  unary n ++ unary e ++ unary l ++ join (fun j => pair (T j)) ++
    join (fun j => pair (links j) ++ field (q j).num.natAbs ++ field (q j).den)

def costs {l : ℕ} (c : Fin l → ℚ) := join fun j => rational (c j)

/-- One bit per original link in increasing index order. -/
def mask {l : ℕ} (S : Finset (Fin l)) := List.ofFn (fun j : Fin l => decide (j ∈ S))

end BitModel

private theorem mask_eq {l : ℕ} (S : Finset (Fin l)) :
    WTAP.Time.mask (WTAP.Time.outLab l) S = BitModel.mask S := by
  let : DecidableEq (Fin l) := fun i j => Classical.propDecidable (i = j)
  rw [WTAP.Time.mask, WTAP.Frontier.Raw.ofFn_outLab (fun j => decide (j ∈ S)), BitModel.mask]
  apply congrArg (fun f : Fin l → Bool => List.ofFn f)
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]

/-- The rounder reads the tree and links labelled with a feasible rational
Cut LP vector, followed by the costs. It returns an augmentation on the
original links, with no restriction on the degrees of the input tree. -/
theorem binary_rounder :
    ∃ round : List Bool → List Bool, BitModel.Polynomial round ∧
      ∀ (n e l : ℕ) (T : Fin e → Bool → Fin n) (links : Fin l → Bool → Fin n)
        (x c : Fin l → ℚ), Tree T → Feasible T links (fun i => (x i : ℝ)) →
        (∀ i, 0 ≤ c i) →
        ∃ S, round (BitModel.input T links x ++ BitModel.costs c) = BitModel.mask S ∧
          Safe T links S ∧ (∑ i ∈ S, (c i : ℝ)) ≤
            185998001/100000000 * ∑ i, (c i : ℝ) * (x i : ℝ) := by
  obtain ⟨f,htime,hf⟩ := WTAP.Compact.binary_rounder
  refine ⟨f,htime,?_⟩
  intro n e l T links x c ht hx hc
  let I : WTAP.Time.Input := ⟨n,e,l,T,links,x,⟨ht.1,ht.2.1,ht.2.2⟩,toCut hx⟩
  obtain ⟨S,heq,hs,hbound⟩ := hf I c hc
  exact ⟨S,heq.trans (mask_eq S),hs,hbound⟩

/-- The full algorithm reads only the tree, links and nonnegative rational
costs. Failure is exact. On success the output mask meets the stated bound
against every feasible real Cut LP vector and every augmentation. -/
theorem weighted_tree_augmentation :
    ∃ algorithm : List Bool → List Bool, BitModel.Polynomial algorithm ∧
      ∀ (n e l : ℕ) (T : Fin e → Bool → Fin n) (links : Fin l → Bool → Fin n)
        (c : Fin l → ℚ), Tree T → (∀ i, 0 ≤ c i) →
        (algorithm (BitModel.input T links c) = [false] ↔ ¬ ∃ S, Safe T links S) ∧
        ((∃ S, algorithm (BitModel.input T links c) = true :: BitModel.mask S ∧
          Safe T links S ∧
          (∀ z, Feasible T links z →
            (∑ i ∈ S, (c i : ℝ)) ≤ 185998001/100000000 * ∑ i, (c i : ℝ) * z i) ∧
          (∀ A, Safe T links A →
            (∑ i ∈ S, (c i : ℝ)) ≤ 185998001/100000000 * ∑ i ∈ A, (c i : ℝ))) ∨
         (algorithm (BitModel.input T links c) = [false] ∧ (¬ ∃ S, Safe T links S) ∧
           (¬ ∃ z, Feasible T links z))) := by
  obtain ⟨f,htime,hf⟩ := WTAP.Compact.weighted_tree_augmentation
  refine ⟨f,htime,?_⟩
  intro n e l T links c ht hc
  let I : WTAP.Frontier.Optimize.Instance := ⟨n,e,l,T,links,c,⟨ht.1,ht.2.1,ht.2.2⟩,hc⟩
  obtain ⟨hfail,hout⟩ := hf I
  refine ⟨hfail,?_⟩
  rcases hout with ⟨S,heq,hs,hfrac,hint⟩ | ⟨heq,hno,hcut⟩
  · exact Or.inl ⟨S,heq.trans (congrArg (List.cons true) (mask_eq S)),hs,
      fun z hz => hfrac z (toCut hz),hint⟩
  · exact Or.inr ⟨heq,hno,fun ⟨z,hz⟩ => hcut ⟨z,toCut hz⟩⟩

end TreeAugmentation

#print axioms TreeAugmentation.binary_rounding
#print axioms TreeAugmentation.analytic_rounding
#print axioms TreeAugmentation.analytic_gap
#print axioms TreeAugmentation.strict_barrier
#print axioms TreeAugmentation.table_rounding
#print axioms TreeAugmentation.table_gap
#print axioms TreeAugmentation.compact_rounding
#print axioms TreeAugmentation.compact_gap
#print axioms TreeAugmentation.binary_rounder
#print axioms TreeAugmentation.weighted_tree_augmentation
