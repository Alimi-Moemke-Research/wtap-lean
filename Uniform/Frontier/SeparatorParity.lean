module

public import Uniform.Frontier.SeparatorSigned
public import Uniform.Frontier.TCutCore

@[expose] public section

/-! Parity of signed columns and tree differences, adapted from WTAP.Separation. -/
noncomputable section
namespace WTAP.Local.Separation

open Finset Signed Price
open scoped Classical

variable {V K : Type}

section Parity

variable [DecidableEq V] [Fintype V]

/-- Support of an integer column modulo two. -/
def oddSet (f : V → ℤ) := univ.filter (fun v => Odd (f v))

theorem odd_sum (f : V → ℤ) (S : Finset V) :
    Odd (∑ v ∈ S, f v) ↔ Odd (oddSet f ∩ S).card := by
  have he : oddSet f ∩ S = S.filter (fun v => Odd (f v)) := by
    ext v
    simp [oddSet,and_comm]
  rw [he]
  clear he
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha, filter_insert]
    by_cases h : Odd (f a)
    · rw [ite_eq_left h, card_insert_of_notMem (fun hm => ha (mem_filter.mp hm).1)]
      rw [Int.odd_iff, Nat.odd_iff] at ih ⊢
      rw [Int.odd_iff] at h
      omega
    · rw [ite_eq_right h]
      rw [Int.odd_iff, Nat.odd_iff] at ih ⊢
      rw [Int.odd_iff] at h
      omega

omit [Fintype V] in
/-- Add the distinguished vertex exactly when needed to obtain even cardinality. -/
def extend (C : Finset V) : Finset (Option V) :=
  if Odd C.card then insert none (C.image some) else C.image some

omit [Fintype V] in
theorem card_extend (C : Finset V) :
    (extend C).card = C.card + if Odd C.card then 1 else 0 := by
  have h : none ∉ C.image some := by simp
  unfold extend
  split
  · rw [card_insert_of_notMem h,card_image_of_injective _ (Option.some_injective V)]
  · rw [card_image_of_injective _ (Option.some_injective V),Nat.add_zero]

omit [Fintype V] in
theorem even_extend (C : Finset V) : Even (extend C).card := by
  simp only [card_extend, Nat.even_iff, Nat.odd_iff]
  split <;> omega

/-- Express either shore of the graph cut by the side away from `none`. -/
def side (U : Finset (Option V)) : Finset V :=
  univ.filter (fun v => ¬ (some v ∈ U ↔ none ∈ U))

theorem side_image (S : Finset V) : side (S.image some) = S := by
  ext v
  simp [side]

theorem extend_side (C : Finset V) (U : Finset (Option V)) :
    Odd (extend C ∩ U).card ↔ Odd (C ∩ side U).card := by
  by_cases hn : none ∈ U
  · have he : (C ∩ side U).image some = extend C \ U := by
      ext w
      cases w with
      | none => simp [hn]
      | some v => by_cases h : Odd C.card <;> simp [extend,side,hn,h]
    have hc := card_inter_add_card_sdiff (extend C) U
    rw [← he, card_image_of_injective _ (Option.some_injective V)] at hc
    have hh := even_extend C
    rw [Nat.even_iff] at hh
    rw [Nat.odd_iff,Nat.odd_iff]
    omega
  · have he : (C ∩ side U).image some = extend C ∩ U := by
      ext w
      cases w with
      | none => simp [hn]
      | some v => by_cases h : Odd C.card <;> simp [extend,side,hn,h]
    rw [← he, card_image_of_injective _ (Option.some_injective V)]

variable (A : K → V → ℤ) (b : V → ℤ) (hA : Sparse univ A)

omit [DecidableEq V] in
theorem oddSet_small (k : K) (hA : Sparse univ A) : (oddSet (A k)).card ≤ 2 := by
  refine le_trans (card_le_card ?_) (hA.2 k)
  intro v hv
  have ho := (mem_filter.mp hv).2
  exact mem_filter.mpr ⟨mem_univ _, fun hz => by simp [hz] at ho⟩
end Parity

section RowChange

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (D : Tree (Fin n) E) (v : Fin n)

/-- In an incoming-edge column, the only possible off-diagonal term comes
from a row whose destination is strictly earlier. -/
theorem column_sum (S : Finset E) (e : E) :
    (∑ f ∈ S, differences D v f e) =
      (if e ∈ S then (1 : ℤ) else 0) -
        ∑ f, if f ∈ S ∧ D.dst f ≠ v ∧ D.src e = D.dst f then (1 : ℤ) else 0 := by
  simp only [differences, sum_sub_distrib,sum_ite_eq']
  congr 1
  conv_lhs => rw [← univ_inter S,← sum_ite_mem]
  simp only [ite_and]

/-- The diagonal of the difference matrix is one, even modulo two. Hence
two cuts with identical row parity coincide by induction down the tree. -/
theorem parityRows_injective : Function.Injective (parityRows (differences D v)) := by
  intro S T he
  suffices hh : ∀ t, ∀ e, D.dst e = t → (e ∈ S ↔ e ∈ T) from
    Finset.ext fun e => hh _ e rfl
  intro t
  refine wellFounded_lt.induction (C := fun t => ∀ e, D.dst e = t → (e ∈ S ↔ e ∈ T)) t ?_
  intro t ih e ht
  have hoff :
      (∑ f, if f ∈ S ∧ D.dst f ≠ v ∧ D.src e = D.dst f then (1 : ℤ) else 0) =
       ∑ f, if f ∈ T ∧ D.dst f ≠ v ∧ D.src e = D.dst f then (1 : ℤ) else 0 := by
    apply sum_congr rfl
    intro f _
    by_cases h : D.src e = D.dst f
    · have hft : D.dst f < t := by rw [← h, ← ht]; exact D.down e
      simp only [ih _ hft f rfl]
    · simp [h]
  have hm : e ∈ parityRows (differences D v) S ↔ e ∈ parityRows (differences D v) T := by
    rw [he]
  simp only [parityRows,mem_filter,mem_univ,true_and,column_sum,hoff,Int.odd_iff] at hm
  by_cases hs : e ∈ S <;> by_cases ht' : e ∈ T <;>
    simp only [hs,ht',ite_true,ite_false] at hm ⊢ <;> omega

theorem parityRows_surjective : Function.Surjective (parityRows (differences D v)) :=
  Finite.surjective_of_injective (parityRows_injective D v)

omit [DecidableEq E] in
theorem odd_rhs (U : E → E → ℤ) (S : Finset E) :
    Odd (∑ e ∈ S, rhs U e) ↔ Odd (parityRows U S).card := by
  classical
  unfold rhs
  rw [sum_comm]
  simpa only [inter_univ,oddSet,parityRows] using
    odd_sum (fun e => ∑ v ∈ S, U v e) univ

end RowChange
#print axioms parityRows_surjective
end WTAP.Local.Separation
