module

public import Uniform.Frontier.RealGeometry

@[expose] public section


/-! The four repair options are exactly the columns in the price proof. -/
noncomputable section
namespace WTAP.Geometry
open Finset Price
open scoped Classical
variable {n : ℕ} {E L : Type} [Fintype L] [Fintype E] {D : Tree (Fin n) E}
    (A : Arms D L) {k : L → ℕ} {x : L → ℝ}

theorem on_segment (p : Piece A k x) (c : Choice) (e : E) (he : e ∈ seg A p c) :
    A.w p.1 c.2 e ≠ 0 ∧ stage A p c ≤ D.src e := by
  unfold stage
  unfold seg at he
  split
  next h =>
    rw [ite_eq_left h] at he
    exact ⟨(mem_filter.mp he).2.1, activation_le A he⟩
  next h =>
    rw [ite_eq_right h] at he
    have hu := (mem_filter.mp he).2
    exact ⟨hu, ((used_iff A _ _ _).mp hu).1⟩

theorem seg_value (p : Piece A k x) (c : Choice) (e : E) (v : Fin n) :
    (arms A k x).M p c e v =
      if stage A p c = v ∧ e ∈ seg A p c then 1 else 0 := by
  rcases c with ⟨b,j⟩
  cases b
  · by_cases he : A.w p.1 j e = 0
    · simp [Price.Arms.M,arms,stage,seg,fullArm,he]
    · have h := used_one A he
      simp [Price.Arms.M,arms,stage,seg,fullArm,h]
  · change (arms A k x).active p j e v =
      if activation A p j = v ∧ e ∈ saved A p j then 1 else 0
    split
    next h => exact active_one A ((active_iff A _ _ _ _).mpr h.symm)
    next h => exact not_ne_iff.mp (fun h' => h (((active_iff A _ _ _ _).mp h').symm))

theorem allowed_eq (v : Fin n) : Exec.allowed A.birth (v.val+1) =
    univ.filter (fun i => A.birth i ≤ v) := by
  ext i
  simp only [Exec.allowed, mem_filter,mem_univ,true_and,Nat.lt_succ_iff]
  rfl

def plan (k : L → ℕ) (x : L → ℝ) :
    Exec.Options (arms A k x) (path (arms A k x)) where
  atTime := stage A
  seg := seg A
  timing := by
    intro p c
    unfold stage
    split
    · exact birth_le A p _
    · exact le_rfl
  sub := by
    intro p c e he
    exact mem_filter.mpr ⟨mem_univ _,c.2,(on_segment A p c e he).1⟩
  chain := by
    intro p c
    rw [allowed_eq]
    exact nested (arms A k x) (stage A p c) p c.2 (on_segment A p c)
  eqn := seg_value A

#print axioms plan
end WTAP.Geometry
end
