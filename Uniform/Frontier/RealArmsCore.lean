module

public import Uniform.Frontier.TrimSpec

@[expose] public section


/-!
Directed unit flows, arm incidence and fundamental cut paths.
These definitions and proofs are from WTAP.Prices, WTAP.Geometry and
WTAP.Rooted, using the tree and lowest common ancestor from RootSpec.
-/
noncomputable section
open Finset
open scoped Classical

namespace WTAP.Price
def full (side : Bool) : Choice := (false,side)
def keep (side : Bool) : Choice := (true,side)


section Flow
variable {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E]

/-- Flow through a vertex, using the specified end of each directed edge. -/
def flow (u : E → V) (b : E → ℝ) (v : V) := ∑ e, if u e = v then b e else 0

/-- A directed arm encoded by a nonnegative unit flow. Empty arms have zero
divergence. -/
def arm (D : Tree V E) (s t : V) (w : E → ℝ) : Prop :=
  ∀ v, flow D.src w v - flow D.dst w v =
    (if s = v then 1 else 0) - (if t = v then 1 else 0)

end Flow

/-- Only incidence data are needed from the trimming procedure. Specifically,
the two arms are paths with distinct first edges when both are nonempty,
and each activated suffix uses a subset of its original edges. -/
structure Arms {V E : Type*} [Fintype V] [Fintype E] [LinearOrder V]
    (D : Tree V E) (L : Type*) where
  birth : L → V
  tip : L → Bool → V
  w : L → Bool → E → ℝ
  active : L → Bool → E → V → ℝ
  path : ∀ l j, arm D (birth l) (tip l j) (w l j)
  separate : ∀ l e, D.src e = birth l → w l false e = 0 ∨ w l true e = 0
  nonneg : ∀ l j e v, 0 ≤ active l j e v
  contained : ∀ l j e, ∑ v, active l j e v ≤ w l j e


namespace Arms
variable {V E L : Type*} [Fintype V] [Fintype E] [LinearOrder V]
    {D : Tree V E} (A : Arms D L)

def M (l : L) (c : Choice) (e : E) (v : V) :=
  if c.1 then A.active l c.2 e v else if A.birth l = v then A.w l c.2 e else 0

theorem w_nonneg (l : L) (j : Bool) (e : E) : 0 ≤ A.w l j e :=
  (sum_nonneg fun v _ => A.nonneg l j e v).trans (A.contained l j e)

theorem M_nonneg (l : L) (c : Choice) (e : E) (v : V) : 0 ≤ A.M l c e v := by
  unfold M
  split
  · exact A.nonneg _ _ _ _
  · split
    · exact A.w_nonneg _ _ _
    · exact le_rfl

end Arms
end WTAP.Price

namespace WTAP.Geometry

open Price

variable {n : ℕ} {E L : Type} [Fintype E] [Fintype L]
    {D : Tree (Fin n) E} (A : Arms D L)
    {k : L → ℕ} {x : L → ℝ}

/-- The LP path is the union of the two full arms. -/
def path (l : L) : Finset E := univ.filter (fun e => ∃ j, A.w l j e ≠ 0)

/-- Ties between links born at the same vertex can be resolved arbitrarily. -/
def Ordered (k : L → ℕ) : Prop := ∀ i l, k i < k l → A.birth i ≤ A.birth l

end WTAP.Geometry

namespace WTAP.Rooted
open Price
variable {n : ℕ} {E L : Type} (D : Tree (Fin n) E)
    {r : Fin n} (hr : ∀ v, Below D r v)

theorem weight_nonneg {s t : Fin n} (h : Below D s t) (e : E) : 0 ≤ weight D s t e := by
  unfold weight shore
  by_cases hs : Below D (D.dst e) s
  · simp [hs, Geometry.below_trans hs h]
  · simp [hs]; split <;> simp

/-- Descending across one tree edge changes only its own cut indicator. -/
lemma shore_down (i e : E) :
    shore D (D.dst i) e = shore D (D.src i) e + if e = i then 1 else 0 := by
  by_cases h : e = i
  · subst i
    have hn : ¬ Below D (D.dst e) (D.src e) := fun h => (D.down e).not_ge h.le
    simp [shore, Below.self,hn]
  · have hh : Below D (D.dst e) (D.dst i) ↔ Below D (D.dst e) (D.src i) :=
      ⟨fun h' => h'.up (fun he => h (D.single he.symm)) rfl, Below.down i⟩
    simp [shore,hh,h]

variable [Fintype E]

private lemma flow_down (u : E → Fin n) (i : E) (s v : Fin n) :
    flow u (weight D s (D.dst i)) v =
      flow u (weight D s (D.src i)) v + if u i = v then 1 else 0 := by
  have h (e : E) : (if u e = v then weight D s (D.dst i) e else 0) =
      (if u e = v then weight D s (D.src i) e else 0) +
      (if e = i then (if u e = v then (1 : ℝ) else 0) else 0) := by
    unfold weight
    rw [shore_down]
    by_cases h : u e = v <;> simp [h]
    rw [add_sub_right_comm]
  unfold flow
  simp_rw [h]
  rw [sum_add_distrib, sum_ite_eq']
  simp

theorem weight_arm {s t : Fin n} (h : Below D s t) : arm D s t (weight D s t) := by
  induction h with
  | self => intro v; simp [flow,weight]
  | down i _ ih =>
    intro v
    rw [flow_down,flow_down]
    rw [add_sub_add_comm, ih v, sub_add_sub_cancel]


omit [Fintype E] in
/-- The two arms have disjoint support, including when a tip is the apex. -/
theorem separate (ends : Bool → Fin n) (e : E) :
    weight D (lca D hr ends) (ends false) e = 0 ∨
    weight D (lca D hr ends) (ends true) e = 0 := by
  by_cases hf : Below D (D.dst e) (ends false) <;>
    by_cases ht : Below D (D.dst e) (ends true) <;>
      simp [weight,shore,lca_iff,hf,ht]

/-- Initial full arms. The subsequent trimming procedure determines activation. -/
def arms (ends : L → Bool → Fin n) : Arms D L where
  birth l := lca D hr (ends l)
  tip := ends
  w l j := weight D (lca D hr (ends l)) (ends l j)
  active _ _ _ _ := 0
  path l j := weight_arm D (lca_below D hr (ends l) j)
  separate l e _ := separate D hr (ends l) e
  nonneg _ _ _ _ := le_rfl
  contained l j e := by
    rw [sum_const_zero]
    exact weight_nonneg D (lca_below D hr (ends l) j) e

theorem mem_path (ends : L → Bool → Fin n) (l : L) (e : E) :
    e ∈ Geometry.path (arms D hr ends) l ↔
      Xor (Below D (D.dst e) (ends l false)) (Below D (D.dst e) (ends l true)) := by
  by_cases hf : Below D (D.dst e) (ends l false) <;>
    by_cases ht : Below D (D.dst e) (ends l true) <;>
      simp [Geometry.path,arms,weight,shore,lca_iff,Bool.exists_bool,Xor,hf,ht]

theorem path_eq (ends : L → Bool → Fin n) :
    Geometry.path (arms D hr ends) = cutPath D ends := by
  funext l
  ext e
  rw [mem_path]
  simp [cutPath]

theorem cut_iff [Fintype L] (ends : L → Bool → Fin n) (x : L → ℝ) :
    Cut (Geometry.path (arms D hr ends)) x ↔ Cut (cutPath D ends) x := by
  rw [path_eq]

#print axioms arms
#print axioms cut_iff
end WTAP.Rooted
end
