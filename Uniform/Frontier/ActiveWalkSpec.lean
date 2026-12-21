module

public import Uniform.Frontier.ActiveWalk

@[expose] public section

/-! A valid inner execution never trips the size check. It returns exactly
the incidence mask of the vertex computed by the finite mathematical walk. -/
namespace WTAP.Frontier.Active
open WTAP.Time Decomp Separator Turing.MultiTapeTM ComputableInPolyTime

variable {E L : Type} [Fintype L] [Fintype E] [DecidableEq E] [DecidableEq L]
  (P : L → Finset E) (lab : Fin (Fintype.card L) ≃ L)

structure Faithful (run : Oracle) (I : Separator.Input) (s : Decomp.Sep L E) : Prop where
  cols_eq : cols I = Fintype.card L
  edges_eq : I.1 = Fintype.card E
  same : Tracks P lab run I s
  correct : IsSep P s

variable {P lab} {run : Oracle} {I : Separator.Input} {s : Decomp.Sep L E}
  (C : KernelBound) (H : Faithful P lab run I s)

include H
theorem Faithful.scale : scaleBound I = mulCap L E := by
  rw [scaleBound,H.cols_eq,H.edges_eq,mulCap]

theorem Faithful.step : stepBound C I = capD C L E := by
  rw [stepBound,H.scale,exponent,H.cols_eq,H.edges_eq]
  rfl

theorem Faithful.rounds (b : ℕ) : Active.rounds C I b = Decomp.inner C L E b := by
  rw [Active.rounds,exponent,H.cols_eq,H.edges_eq]
  rfl

theorem walk_eq {x : Decomp.Data L} {k f : ℕ} {R : List (Row L E)}
    (hx : Cone P (real x)) (hp : 0 < x none)
    (hc : R.length + k ≤ Fintype.card L)
    (hf : (capD C L E)^(k+2) * (x none).toNat + 1 ≤ 2^f) :
    select (((walkStep C run (I,f))^[k] (Separator.vec lab x,
      R.map (fun r => Separator.row P lab r))).1) =
      mask lab (Decomp.walk C lab P s f k R x).1 := by
  induction k generalizing x R with
  | zero => exact select_spec lab x
  | succ k ih =>
    let v := dir lab P R
    let m := hop C P s x v f
    have hv : Direction C P R v := dir_spec lab P R C (by omega)
    have hh : topD C x E ≤ 2^f := (Nat.succ_le_succ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right capD_pos (by omega : 2 ≤ k+1+2)))).trans hf
    have hm : Advance C P x v f m := hop_spec H.correct hx hp hv hh
    have hn := next_bound hm.cap hf
    have hb : (m.y none).toNat ≤ 2^f :=
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos capD_pos)).trans (Nat.le_of_succ_le hn)
    have small : (encProd vectorEnc vectorEnc
        (Separator.vec lab m.y,Separator.row P lab m.r)).length ≤ walkBound (I,f) := by
      rw [length_encProd]
      simp only [walkBound,H.cols_eq,H.edges_eq]
      exact Nat.add_le_add (Nat.succ_le_succ
        (Nat.mul_le_mul_left 2 (feasible_bits lab hm.feasible hb))) (row_bits P lab m.r)
    rw [Function.iterate_succ_apply,Decomp.walk]
    have eq : walkStep C run (I,f) (Separator.vec lab x,
        R.map (fun r => Separator.row P lab r)) =
        (Separator.vec lab m.y,(m.r::R).map (fun r => Separator.row P lab r)) := by
      simp only [walkStep,H.cols_eq,tangent_spec,H.step C,jump_spec H.same]
      exact push_spec vectorEnc _ _ small
    rw [eq]
    exact ih hm.feasible hm.pos (by simp only [List.length_cons]; omega) hn

theorem findMask_spec (he : Fintype.card E ≤ Fintype.card L)
    {x : Decomp.Data L} {b : ℕ} (hx : Cone P (real x)) (hp : 0 < x none)
    (hb : (x none).toNat ≤ 2^b) :
    findMask C run I b (Separator.vec lab x) = mask lab (Decomp.choose C lab P s b x).1 := by
  rw [findMask,H.cols_eq,H.rounds C]
  exact walk_eq C H (R := []) hx hp (by simp) (inner_bits he hb)

#print axioms findMask_spec
end WTAP.Frontier.Active
