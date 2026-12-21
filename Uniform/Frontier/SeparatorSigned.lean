module

public import Uniform.Frontier.RealGeometry
public import Uniform.Frontier.RealOddCore

@[expose] public section


/-! Signed path differences, adapted from WTAP.Rooted. -/
noncomputable section
namespace WTAP.Local.Signed

open Finset
open scoped Classical

variable {V K : Type} [Fintype K]

/-- Each column is supported on at most two vertices, with arbitrary orientations. -/
def Sparse (H : Finset V) (A : K → V → ℤ) : Prop :=
  (∀ l v, v ∈ H → -1 ≤ A l v ∧ A l v ≤ 1) ∧
  ∀ l, (H.filter fun v => A l v ≠ 0).card ≤ 2

variable {E L : Type} [DecidableEq E] [Fintype E] [Fintype L]

/-- Row transformation U is applied to the equalities load − slack = 1. -/
def matrix (P : L → Finset E) (U : E → E → ℤ) : L ⊕ E → E → ℤ :=
  Sum.elim (fun l v => ∑ e ∈ P l, U v e) (fun e v => -U v e)

def rhs (U : E → E → ℤ) (v : E) := ∑ e, U v e

def transform (U : E → E → ℤ) (r : E → ℝ) (v : E) : ℝ :=
  ∑ e, (U v e : ℝ) * r e

def withSlack (P : L → Finset E) (x : L → ℝ) : L ⊕ E → ℝ :=
  Sum.elim x (fun e => load P x e - 1)

def parityRows (U : E → E → ℤ) (S : Finset E) : Finset E :=
  univ.filter (fun e => Odd (∑ v ∈ S, U v e))

section Tree
omit [Fintype L]

open WTAP.Price

variable {n : ℕ} (D : Tree (Fin n) E) (v : Fin n)

/-- Take differences of neighboring rows, omitting the (local) root row. -/
def differences (e f : E) : ℤ :=
  (if e = f then 1 else 0) - (if D.dst e ≠ v ∧ D.src f = D.dst e then 1 else 0)

theorem differences_apply (x : E → ℝ) (e : E) :
    transform (differences D v) x e =
      x e - if D.dst e = v then 0 else flow D.src x (D.dst e) := by
  by_cases h : D.dst e = v <;>
    simp [transform, differences, flow, sub_mul, sum_sub_distrib, ite_mul, h]

theorem differences_inj : Function.Injective (transform (differences D v)) := by
  intro x y he
  suffices hh : ∀ t, ∀ e, D.dst e = t → x e = y e from funext fun e => hh _ e rfl
  intro t
  refine wellFounded_gt.induction (C := fun t => ∀ e, D.dst e = t → x e = y e) t ?_
  intro t ih e ht
  have H := congrFun he e
  rw [differences_apply, differences_apply, ht] at H
  have hf : flow D.src x t = flow D.src y t := by
    unfold flow
    apply sum_congr rfl
    intro f _
    by_cases h : D.src f = t
    · simp [h, ih (D.dst f) (h ▸ D.down f) f rfl]
    · simp [h]
  rw [hf] at H
  exact sub_left_inj.mp H

private theorem column_small (f : E) :
    (univ.filter (fun e => differences D v e f ≠ 0)).card ≤ 2 := by
  have hp : (univ.filter fun e => D.src f = D.dst e).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact D.single ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have hs : univ.filter (fun e => differences D v e f ≠ 0) ⊆
      insert f (univ.filter fun e => D.src f = D.dst e) := by
    intro e he
    by_cases h : e = f
    · exact mem_insert.mpr (.inl h)
    · apply mem_insert.mpr
      right
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra hn
      exact (mem_filter.mp he).2 (by simp [differences,h,hn])
  exact (card_le_card hs).trans ((card_insert_le f _).trans (Nat.add_le_add_right hp 1))

variable {D} (A : Arms D L)

omit [DecidableEq E] in
private theorem delta_arm (l : L) (j : Bool) (e : E) (hv : A.birth l = v) :
    A.w l j e - (if D.dst e = v then 0 else flow D.src (A.w l j) (D.dst e)) =
      if D.dst e = A.tip l j ∧ D.dst e ≠ v then 1 else 0 := by
  by_cases h : D.dst e = v
  · have hw : A.w l j e = 0 := by
      by_contra hn
      have hh := arm_reachable (A.path l j) (A.w_nonneg l j) hn
      exact (D.down e).not_ge (by simpa [hv,← h] using hh.le)
    simp [h,hw]
  · have hh := A.path l j (D.dst e)
    rw [entering _ _ rfl, hv, ite_eq_right (Ne.symm h)] at hh
    by_cases ht : D.dst e = A.tip l j
    · simp [h,ht.symm] at hh ⊢
      linarith
    · simp [h,ht,Ne.symm ht] at hh ⊢
      linarith


private theorem transform_arm (l : L) (j : Bool) (e : E) (hv : A.birth l = v) :
    transform (differences D v) (A.w l j) e =
      if D.dst e = A.tip l j ∧ D.dst e ≠ v then 1 else 0 := by
  rw [differences_apply,delta_arm v A l j e hv]

/-- Difference of the path indicators. Only the two tips can supply a nonzero entry. -/
theorem transform_path (l : L) (e : E) (hv : A.birth l = v) :
    (∑ f ∈ Geometry.path A l, differences D v e f) =
      (if D.dst e = A.tip l false ∧ D.dst e ≠ v then (1 : ℤ) else 0) +
      (if D.dst e = A.tip l true ∧ D.dst e ≠ v then (1 : ℤ) else 0) := by
  have hw (f : E) :
      (if f ∈ Geometry.path A l then (1 : ℝ) else 0) = A.w l false f + A.w l true f := by
    have hh := Geometry.disjoint_arms A l f
    by_cases h0 : A.w l false f = 0
    · by_cases h1 : A.w l true f = 0
      · simp [Geometry.path,Bool.exists_bool,h0,h1]
      · simp [Geometry.path,Bool.exists_bool,h0, Geometry.used_one A h1]
    · simp [Geometry.path,Bool.exists_bool,hh.resolve_left h0, Geometry.used_one A h0]
  have h : ((∑ f ∈ Geometry.path A l, differences D v e f : ℤ) : ℝ) =
      transform (differences D v) (A.w l false) e +
      transform (differences D v) (A.w l true) e := by
    rw [Int.cast_sum]
    calc
      _ = ∑ f, (differences D v e f : ℝ) *
          (if f ∈ Geometry.path A l then (1 : ℝ) else 0) := by
        simp [mul_ite,sum_ite_mem]
      _ = _ := by simp only [hw, transform,mul_add,sum_add_distrib]
  rw [transform_arm v A l false e hv, transform_arm v A l true e hv] at h
  exact_mod_cast h

private theorem path_small (l : L) (hv : A.birth l = v) :
    (univ.filter (fun e => (∑ f ∈ Geometry.path A l, differences D v e f) ≠ 0)).card ≤ 2 := by
  let S := univ.filter (fun e => (∑ f ∈ Geometry.path A l, differences D v e f) ≠ 0)
  have hs : S.image D.dst ⊆ {A.tip l false,A.tip l true} := by
    intro w hw
    obtain ⟨e,he,rfl⟩ := mem_image.mp hw
    have h := (mem_filter.mp he).2
    rw [transform_path v A l e hv] at h
    by_contra hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    simp [hn.1,hn.2] at h
  rw [← card_image_of_injOn D.single.injOn]
  exact (card_le_card hs).trans (by simpa using card_insert_le (A.tip l false) ({A.tip l true} : Finset (Fin n)))

private theorem path_interval (l : L) (e : E) (hv : A.birth l = v) :
    -1 ≤ (∑ f ∈ Geometry.path A l, differences D v e f) ∧
        (∑ f ∈ Geometry.path A l, differences D v e f) ≤ 1 := by
  constructor
  · rw [transform_path v A l e hv]
    split <;> split <;> norm_num
  · unfold differences
    rw [sum_sub_distrib,sum_ite_eq]
    have hn : (0 : ℤ) ≤ ∑ f ∈ Geometry.path A l,
        if D.dst e ≠ v ∧ D.src f = D.dst e then 1 else 0 := by
      exact sum_nonneg fun f _ => by split <;> norm_num
    exact (sub_le_self _ hn).trans (by split <;> norm_num)


/-- The finite family of local labels may repeat original links arbitrarily. -/
theorem sparse_at_apex {I : Type} (label : I → L) (hv : ∀ i, A.birth (label i) = v) :
    Sparse univ (matrix (augment (Geometry.path A ∘ label)) (differences D v)) := by
  let P := Geometry.path A ∘ label
  let U := differences D v
  have hs (t e : E) : matrix (augment P) U (.inl (.inr t)) e = U e t := by
    simp [matrix,augment]
  change Sparse univ (matrix (augment P) U)
  constructor
  · rintro ((i|f)|f) e _
    · exact path_interval v A (label i) e (hv i)
    · rw [hs]; unfold U differences; split <;> split <;> norm_num
    · change -1 ≤ -U e f ∧ -U e f ≤ 1
      unfold U differences; split <;> split <;> norm_num
  · rintro ((i|f)|f)
    · exact path_small v A (label i) (hv i)
    · simp only [hs]
      exact column_small D v f
    · simpa only [matrix, Sum.elim_inr, neg_ne_zero] using column_small D v f

#print axioms sparse_at_apex
end Tree
end WTAP.Local.Signed
