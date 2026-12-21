module

public import Uniform.Frontier.RealBranch
public import Uniform.Frontier.RealBranchInteger
public import Uniform.Frontier.RealBranchStages

@[expose] public section

/-! # The instance of the finite test from Appendix A
The potential is read verbatim as part of this source. The program
tests its entries, including endpoints, so there is no assumption that
the parsing operation gives the intended potential. The table comes
from the same Lean definitions as the tests of bonus functions and
profile budgets. -/

namespace WTAP.Cert.IntCheck

def encode (a : List ℕ) : Array ℤ := (a.map Int.ofNat).toArray

def toRow (t : Branch.Row) : Row :=
  ⟨encode (Branch.profile t), encode (Branch.table t), Branch.cap t⟩

def rows : List Row :=
  let ids := List.finRange 16
  toRow .base :: ids.flatMap fun i =>
    [toRow (.same i), toRow (.light i), toRow (.heavy i)]

def values : Array ℤ :=
  (((include_str "../../Cert/z.txt").splitOn "\n").filterMap String.toInt?).toArray

def accepted : Bool := check rows values

end WTAP.Cert.IntCheck


/-!
# From a Boolean on integers to Lemma 7.1 on real numbers

The statement in this file has one remaining Boolean condition. The
optional file Cert.Complete provides a separate proof with native
evaluation of this condition. This separation makes the trust boundary
visible even when downstream users need only the reduction.
-/

namespace WTAP.Cert.IntCheck

theorem toRow_mem (t : Branch.Row) : toRow t ∈ rows := by
  cases t with
  | base => exact List.mem_cons_self
  | heavy i =>
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, by simp, by simp⟩)
  | light i =>
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, by simp, by simp⟩)
  | same i =>
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, by simp, by simp⟩)

private theorem read_encode (a : List ℕ) (j : ℕ) :
    readAt (encode a) j = (Branch.entry a j : ℤ) := by
  simp only [readAt, encode, Branch.entry, List.getElem?_toArray, List.getElem?_map]
  cases a[j]? <;> rfl

theorem concrete_weight (t : Branch.Row) : weight (toRow t) = Branch.w t := by
  funext j
  unfold weight Branch.w Branch.rawW toRow
  simp only [read_encode, Int.cast_natCast]

theorem concrete_pay (t : Branch.Row) : pay (toRow t) = Branch.p t := by
  funext j
  unfold pay Branch.p Branch.rawP toRow
  simp only [read_encode, Int.cast_natCast]

theorem mu_exact : mu = 0.547358 := by norm_num [mu]

theorem concrete_knots (u : Array Int) (t : Branch.Row) :
    KnotTests (Branch.w t) (Branch.p t) 0.547358 (Branch.Q t) (pot u) (bounds rows u) := by
  have h := knot_tests rows u _ (toRow_mem t)
  rw [concrete_weight, concrete_pay, mu_exact] at h
  exact h

theorem concrete_tests (u : Array Int) (ht : check rows u = true) :
    Grid.PotentialTests 0.547358 0.048711 (pot u) (bounds rows u) := by
  obtain ⟨h0,hN,hs⟩ := endpoints u (Bool.and_eq_true_iff.mp ht).1
  refine ⟨h0,?_,hs,?_⟩
  · rw [show (0.048711:ℝ) = 48711/1000000 by norm_num]
    exact hN
  · rw [← mu_exact]
    exact chord_tests rows u ht

noncomputable section

/-- All four oriented types, with the two possibilities sharing a
light bonus entry combined into one side. -/
def side (t : Branch.Row) : Strong.Side :=
  ⟨fun b => Branch.w (Branch.variant t b), Branch.p t, Branch.Q t⟩

theorem concrete_side (u : Array Int) (ht : check rows u = true) (t : Branch.Row) :
    Strong.Tested (pot u) (side t) := by
  refine Strong.finite_to_real (concrete_tests u ht) (Branch.K t)
    (fun b => Branch.height (Branch.variant t b)) (Branch.tests t) (Branch.domain t) ?_
  intro b
  have hk := concrete_knots u (Branch.variant t b)
  rw [Branch.variant_p, Branch.variant_Q] at hk
  exact hk

/-- Lemma 7.1 in terms of the explicitly specified interpolant. -/
def NumericalLemma : Prop :=
  let Z := Grid.Z (pot values)
  Z 0 = 1 ∧ Z 1 ≤ -0.048711 ∧
  ∀ t : Branch.Row, ∀ r q a : ℝ, 0 ≤ q → q ≤ r → q ≤ Branch.Q t → 0 ≤ a → r + a ≤ 1 →
    Z r - 0.547358*a - gain (Branch.w t) a (Z r + 0.547358 * (r-q)) -
      min (0.547358*a) (Branch.P t q) ≤ Z (r+a)

theorem numerical_of_accepted (ht : accepted = true) : NumericalLemma := by
  have tests := concrete_tests values ht
  have h := tests.endpoints
  exact ⟨h.1, h.2, Branch.row_step tests (concrete_knots values)⟩


/-- The arithmetic is completely separate from constructing a rounding
trace. This property states only what one can conclude from such a trace. -/
def StageConclusion : Prop :=
  ∀ {E L : Type} [Fintype L] {path : L → Finset E}
    {x : L → ℝ} {D : ℕ → Law L} {n : ℕ},
    Spend n D x Strong.g Strong.μ →
      (∀ e, ∃ (c : Counts n) (B : ℕ → ℝ) (t : ℕ → Branch.Row),
        (∀ i < n, c.q i ≤ Branch.Q (t i)) ∧
        Progress c (fun i => (D i).miss path e) Strong.μ Strong.k
          (fun i => Branch.P (t i)) (fun i => (side (t i)).G) B) →
    Rounding path x (93333/50000)

theorem stages_of_accepted (ht : accepted = true) : StageConclusion := by
  intro E L inst path x D n spend hedge
  apply Strong.of_stages (concrete_tests values ht) spend
  intro e
  obtain ⟨c,B,t,hq,exec⟩ := hedge e
  exact ⟨c,B,fun i => side (t i),fun i _ => concrete_side values ht (t i),hq,exec⟩

end
#print axioms concrete_side
#print axioms numerical_of_accepted
#print axioms stages_of_accepted

end WTAP.Cert.IntCheck

namespace WTAP.Geometry
open Cert.IntCheck

theorem side_tested {z : ℕ → ℝ} {M : ℕ → ℕ → ℝ}
    (hz : Grid.PotentialTests Strong.μ Strong.k z M)
    (htest : ∀ t, Cert.KnotTests (Branch.w t) (Branch.p t) Strong.μ (Branch.Q t) z M)
    (t : Branch.Row) : Strong.Tested z (side t) := by
  constructor
  · intro b
    exact Branch.height (Branch.variant t b)
  · intro b r q a hq hqr hQ ha hra
    have hu := Branch.row_step hz htest (Branch.variant t b) r q a hq hqr
      (by rw [Branch.variant_Q]; exact hQ) ha hra
    rw [Branch.variant_p] at hu
    exact hu
#print axioms side_tested
end WTAP.Geometry
