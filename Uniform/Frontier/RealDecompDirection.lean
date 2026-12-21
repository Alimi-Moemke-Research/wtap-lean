module

public import Uniform.Frontier.RealDecompRay
public import Uniform.Frontier.RealDecompKernel

@[expose] public section

/-!
A direction on the current active rows. The coefficient table has
one column per label and one row per tight constraint discovered so far.
Every coefficient is at most the number of edges plus one. Clearing
CSLib's rational kernel vector gives the required integer direction.
-/
namespace WTAP.Time.Decomp
open Finset Local Local.Separation WTAP.Frontier.Active Cslib.LinearAlgebra
open Turing.MultiTapeTM

variable {L E : Type} [Fintype L] [Fintype E] [DecidableEq E] [DecidableEq L]

def coeffD (P : L → Finset E) (r : Row L E) (l : L) : ℕ :=
  match r with
  | .inl none => 0
  | .inl (some i) => if i = l then 1 else 0
  | .inr (.inl i) => if i = l then 1 else 0
  | .inr (.inr (.inl e)) => if e ∈ P l then 1 else 0
  | .inr (.inr (.inr B)) => coeff P B.val l

omit [Fintype L] in
theorem coeffD_bound (P : L → Finset E) (r : Row L E) (l : L) :
    coeffD P r l ≤ Fintype.card E + 1 := by
  rcases r with (_|i)|i|e|B
  · exact Nat.zero_le _
  · simp only [coeffD]; split <;> omega
  · simp only [coeffD]; split <;> omega
  · simp only [coeffD]; split <;> omega
  · exact (coeff_bound P B.val l).trans (Nat.succ_le_succ (card_le_univ _))

def matrixBits (l e : ℕ) :=
  2*l + 1 + (2*l + 1 + l*(2*(l*(2*(2*(e+1)+4)+1))+1))

def mag (K : KernelBound) (L E : Type) [Fintype L] [Fintype E] :=
  2 ^ width K (matrixBits (Fintype.card L) (Fintype.card E))

variable (lab : Fin (Fintype.card L) ≃ L) (P : L → Finset E) (R : List (Row L E))

def activeMatrix : RatTable :=
  ⟨R.length,Fintype.card L,R.map fun r => List.ofFn fun i => (coeffD P r (lab i) : ℚ)⟩

omit [Fintype E] in
theorem matrix_entry (i : Fin R.length) (j : Fin (Fintype.card L)) :
    (activeMatrix lab P R).entry i.val j.val = (coeffD P R[i.val] (lab j) : ℚ) := by
  simp [Cslib.RowTable.entry,activeMatrix]

theorem matrix_size (h : R.length < Fintype.card L) :
    (RatTable.enc (activeMatrix lab P R)).length ≤
      matrixBits (Fintype.card L) (Fintype.card E) := by
  have wf : (activeMatrix lab P R).WellFormed := by
    refine ⟨by simp [activeMatrix],?_⟩
    intro w hw
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hw
    simp [activeMatrix]
  have small : ∀ i < R.length, ∀ j < Fintype.card L,
      (encRat ((activeMatrix lab P R).entry i j)).length ≤ 2*(Fintype.card E + 1)+4 := by
    intro i hi j hj
    rw [matrix_entry lab P R ⟨i,hi⟩ ⟨j,hj⟩,length_encRat,Rat.num_natCast,
      Rat.den_natCast,Int.natAbs_natCast]
    dsimp only
    have hn := (Nat.size_le_self _).trans (coeffD_bound P R[i] (lab ⟨j,hj⟩))
    have h₁ : Nat.size 1 = 1 := by decide
    omega
  refine (RatTable.length_enc_le wf small).trans ?_
  simp only [activeMatrix,matrixBits]
  gcongr

def dir : Data L
  | none => 0
  | some l => vector (activeMatrix lab P R) (lab.symm l)

structure Direction (K : KernelBound) (P : L → Finset E) (R : List (Row L E)) (v : Data L) : Prop where
  mass : v none = 0
  nonzero : ∃ l, v (some l) ≠ 0
  size : ∀ i, (v i).natAbs ≤ mag K L E
  vanish : ∀ r ∈ R, evalZ P v r = 0

theorem dir_spec (K : KernelBound) (hk : R.length < Fintype.card L) :
    Direction K P R (dir lab P R) := by
  let M := activeMatrix lab P R
  obtain ⟨⟨j,hj⟩,hz⟩ := kernel_spec M hk
  have get (i : Fin (Fintype.card L)) : dir lab P R (some (lab i)) = vector M i := by
    rw [dir,lab.symm_apply_apply]
  refine ⟨rfl,⟨lab j,(get j).trans_ne hj⟩,?_,?_⟩
  · rintro (_|l)
    · exact Nat.zero_le _
    · exact vector_bound K M (matrix_size lab P R hk) _
  · intro r hr
    obtain ⟨i,hi,h⟩ := List.mem_iff_getElem.mp hr
    have hm : ∑ l, (coeffD P r l : ℤ) * dir lab P R (some l) = 0 := by
      rw [← lab.sum_comp]
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_sum,Int.cast_zero]
      refine Eq.trans (sum_congr rfl ?_) (hz ⟨i,hi⟩)
      intro l _
      rw [Int.cast_mul,Int.cast_natCast,get]
      exact congrArg (· * (vector M l : ℚ)) ((matrix_entry lab P R ⟨i,hi⟩ l).trans
        (by rw [h])).symm
    have hn : dir lab P R none = 0 := rfl
    rcases r with (_|i)|i|e|B <;>
      simp [evalZ,coeffD,hn,ite_mul] at hm ⊢ <;> exact hm

#print axioms dir_spec
end WTAP.Time.Decomp
