module

public import Uniform.Frontier.SeparatorNetwork
public import Uniform.Frontier.SeparatorTime

@[expose] public section

/-!
Strong separation for the homogeneous local LP with a common apex.
The executable machine reads only the two incidence tables and the
integer point. The proof uses sparsity and parity surjectivity of
tree differences and needs no integrality hypothesis.
-/
namespace WTAP.Frontier.Separator
open Finset WTAP.Local WTAP.Local.Separation Signed WTAP.Time WTAP.Time.Decomp WTAP.Price

variable {E L : Type} {n : ℕ} [LinearOrder E] [Fintype E] [Fintype L] [DecidableEq L]
    (P : L → Finset E) (U : E → E → ℤ)
    (lab : Fin (Fintype.card L) ≃ L) (ed : Fin n ≃ E)
    (ha : Sparse univ (matrix P U)) (hu : Function.Surjective (parityRows U))

include ha hu in
theorem finish_spec (x : Data L) (hx : Regular P x) :
    ∃ r, Valid P x r ∧ finish (encode P U lab ed,vec lab x) =
      r.map (fun a => row P lab a) := by
  by_cases hn : n = 0
  · have h : Cone P (real x) := by
      refine cone_of_regular P x hx fun B hb => ?_
      have hem : B = ∅ := by
        ext e
        have hlt := (ed.symm e).isLt
        omega
      simp [hem] at hb
    exact ⟨none,h,by simp [finish,encode,hn]⟩
  have hex : ∃ W, (network ed P U).tCut W := by
    obtain ⟨V,hv⟩ := decode_onto U hu {ed ⟨0,Nat.pos_of_ne_zero hn⟩}
    exact ⟨V,(terminal ed P U V).mpr (by simp [hv])⟩
  obtain ⟨W,hw,ans⟩ := ParityCut.answer_spec (network ed P U) (weights P x)
    (vertex ed) (labels lab ed) hex
  have hb := (terminal ed P U W).mp hw.1
  have hn' : (encode P U lab ed).1 ≠ 0 := hn
  simp only [finish,decide_eq_true_eq,hn',ite_false,graph_spec P U lab ed x ha,ans,
    show (vec lab x).1 = x none from rfl]
  by_cases h : ((network ed P U).intCapacity (weights P x) W : ℤ) < x none
  · refine ⟨some (oddRow L (decode U W) hb),?_,?_⟩
    · rw [Valid,← cast_eval,Int.cast_lt_zero,capacity_eq P x ed U ha hx W hb]
      exact sub_neg.mpr h
    · rw [ite_eq_left h,recover_spec,oddVector_spec ed P U lab _ hb]
      rfl
  · exact ⟨none,accept_minimum P x ed U ha hu hx W hw (le_of_not_gt h),by simp [h]⟩

include ha hu in
theorem query_spec (x : Data L) :
    ∃ r, Valid P x r ∧ run (encode P U lab ed,vec lab x) =
      r.map (fun a => row P lab a) := by
  rw [run]
  cases h : screen (encode P U lab ed,vec lab x) with
  | none => exact finish_spec P U lab ed ha hu x (screen_none P U lab ed x h)
  | some v =>
    obtain ⟨r,rfl,hr⟩ := screen_some P U lab ed x h
    refine ⟨some r,?_,rfl⟩
    rw [Valid,← cast_eval,Int.cast_lt_zero]
    exact hr

include ha hu in
theorem run_spec :
    ∃ s, IsSep P s ∧ ∀ x, run (encode P U lab ed,vec lab x) =
      (s x).map (fun r => row P lab r) := by
  choose s hs he using query_spec P U lab ed ha hu
  refine ⟨s,⟨?_,?_⟩,he⟩
  · intro x hx
    have H := hs x
    rw [hx] at H
    exact H
  · intro x r hx
    have H := hs x
    rw [hx,Valid,← cast_eval,Int.cast_lt_zero] at H
    exact H

omit [Fintype L] [DecidableEq L] in
theorem apex_spec {I : Type} [Fintype I] [DecidableEq I] {m : ℕ} {D : Tree (Fin m) E}
    (v : Fin m) (A : Arms D L) (label : I → L) (hv : ∀ i, A.birth (label i) = v)
    (lab : Fin (Fintype.card (I ⊕ E)) ≃ I ⊕ E) (ed : Fin n ≃ E) :
    let Q := augment (Geometry.path A ∘ label)
    ∃ s, IsSep Q s ∧ ∀ x, run (encode Q (differences D v) lab ed,vec lab x) =
      (s x).map (fun r => row Q lab r) :=
  run_spec _ _ lab ed (sparse_at_apex v A label hv) (parityRows_surjective D v)

#print axioms run_time
#print axioms run_spec
#print axioms apex_spec
end WTAP.Frontier.Separator
