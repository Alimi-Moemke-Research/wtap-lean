module

public import Uniform.Frontier.ActiveExtraction

@[expose] public section

/-!
The stack built by the outer iteration is exactly the reverse of the
list of mathematical extractions. Its right fold therefore has the
same multipliers and integer numerators as the direct solver.
-/
namespace WTAP.Frontier.Active
open WTAP.Time Decomp Separator Turing.MultiTapeTM ComputableInPolyTime
open Local Local.Separation
variable {E L : Type} [Fintype L] [Fintype E] [DecidableEq E] [DecidableEq L]
  {P : L → Finset E} {lab : Fin (Fintype.card L) ≃ L}
  {run : Oracle} {I : Separator.Input} {s : Decomp.Sep L E}
  (C : KernelBound) (H : Faithful P lab run I s) (hi : OddIntegral P)
  (he : Fintype.card E ≤ Fintype.card L)
  {x : Decomp.Data L} {k f : ℕ}

include H hi he
theorem steps_spec (hx : Cone P (real x))
    (hf : (mulCap L E)^(k+2) * (x none).toNat + 1 ≤ 2^f) :
    ∃ es : List (Extract L),
      (direct C lab P s f k x).1 = es.foldr Result.cons (result0 L) ∧
      ∀ ys, ((passStep C run (I,f))^[k] (Separator.vec lab x,ys)).2 =
        es.reverse.map (pack lab) ++ ys := by
  induction k generalizing x with
  | zero => exact ⟨[],rfl,fun _ => rfl⟩
  | succ k ih =>
    rw [direct]
    split
    next hp =>
      let e := (Decomp.one C lab P s f x).1
      have hh : high x E ≤ 2^f := (Nat.succ_le_succ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right mulCap_pos (by omega : 2 ≤ k+1+2)))).trans hf
      have hg : Good P x e := (one_spec C lab hi H.correct he hx hp hh).1
      have hcap : e.rest x none ≤ (mulCap L E : ℤ) * x none := by
        simp only [Extract.rest,Decomp.next,atom,mul_one]
        exact (sub_le_self _ hg.a_pos.le).trans (mul_le_mul_of_nonneg_right hg.b_cap hp.le)
      have hn := next_bound hcap hf
      have hb : (e.rest x none).toNat ≤ 2^f :=
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos mulCap_pos)).trans (Nat.le_of_succ_le hn)
      have small : (encProd vectorEnc entryEnc
          (Separator.vec lab (e.rest x),pack lab e)).length ≤ passBound (I,f) := by
        rw [length_encProd]
        simp only [passBound,H.cols_eq]
        exact Nat.add_le_add (Nat.succ_le_succ
          (Nat.mul_le_mul_left 2 (feasible_bits lab hg.valid hb))) (entry_bits lab hp hh hg)
      obtain ⟨es,eq,hist⟩ := ih hg.valid hn
      refine ⟨e::es,congrArg (Result.cons e) eq,?_⟩
      intro ys
      have hst : passStep C run (I,f) (Separator.vec lab x,ys) =
          (Separator.vec lab (e.rest x),pack lab e :: ys) := by
        have h : decide (0 < (Separator.vec lab x).1) = true := decide_eq_true hp
        simp only [passStep,h,ite_true,extraction_spec C H he hx hp hh]
        exact push_spec entryEnc _ _ small
      rw [Function.iterate_succ_apply,hst,hist]
      simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
        List.cons_append,List.nil_append]
    next hp =>
      refine ⟨[],rfl,?_⟩
      intro ys
      have fixed : passStep C run (I,f) (Separator.vec lab x,ys) =
          (Separator.vec lab x,ys) := by
        simp only [passStep,Separator.vec,decide_eq_true_eq,hp,ite_false]
      rw [Function.iterate_fixed fixed]
      rfl

theorem history_spec {u b : ℕ} (hu : dim L ≤ u) (hb : (x none).toNat ≤ 2^b)
    (hx : Cone P (real x)) :
    ∃ es : List (Extract L),
      (direct C lab P s (precision u b) (dim L) x).1 = es.foldr Result.cons (result0 L) ∧
      history C run I (precision u b) (Separator.vec lab x) = es.reverse.map (pack lab) := by
  obtain ⟨es,eq,h⟩ := steps_spec C H hi he hx (digits he hu hb)
  refine ⟨es,eq,?_⟩
  rw [history,H.cols_eq]
  exact (h []).trans (List.append_nil _)

#print axioms history_spec
end WTAP.Frontier.Active
