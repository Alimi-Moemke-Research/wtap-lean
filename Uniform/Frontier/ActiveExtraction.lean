module

public import Uniform.Frontier.ActiveDirect
public import Uniform.Frontier.ActiveWalkSpec
public import Uniform.Frontier.RealDecompFaceRun

@[expose] public section

/-! A single output extraction agrees exactly with the mathematical routine. -/
namespace WTAP.Frontier.Active
open WTAP.Time Decomp Separator Turing.MultiTapeTM ComputableInPolyTime

variable {E L : Type} [Fintype L] [Fintype E] [DecidableEq E] [DecidableEq L]
  (P : L → Finset E) (lab : Fin (Fintype.card L) ≃ L)

variable {P lab} {run : Oracle} {I : Separator.Input} {s : Decomp.Sep L E}
  (C : KernelBound) (H : Faithful P lab run I s) {x : Decomp.Data L} {f : ℕ}

omit [Fintype L] in
theorem mask_bits {m : ℕ} (a : Fin m ≃ L) (S : Finset L) :
    (Flow.maskEnc (mask a S)).length ≤ 3*m := by
  have h := length_encList_le encBool (mask a S) (b := 1) (fun _ _ => le_rfl)
  rw [mask,List.length_ofFn] at h
  exact h.trans_eq (Nat.mul_comm m _)

theorem entry_bits (lab : Fin (Fintype.card L) ≃ L) (hp : 0 < x none)
    (hf : high x E ≤ 2^f) {e : Extract L} (hg : Good P x e) :
    (entryEnc (pack lab e)).length ≤ 2*(3*Fintype.card L)+1+(2*(f+2)+1+(f+2)) := by
  have hi : e.b * x none ≤ ((2^f : ℕ) : ℤ) := by
    have hu : mulCap L E * (x none).toNat ≤ 2^f :=
      (Nat.mul_le_mul_right _ (show mulCap L E ≤ (mulCap L E)^2 by
        simpa only [pow_one] using (Nat.pow_le_pow_right (mulCap_pos (L := L) (E := E))
          (by decide : 1 ≤ 2)))).trans (Nat.le_of_succ_le hf)
    refine (mul_le_mul_of_nonneg_right hg.b_cap hp.le).trans ?_
    have hw : (mulCap L E:ℤ)*((x none).toNat:ℤ) ≤ ((2^f : ℕ) : ℤ) := by exact_mod_cast hu
    rwa [Int.toNat_of_nonneg hp.le] at hw
  have ha := int_bits (z := e.a) (f := f) (by have := hg.a_pos; have := hg.a_cap; omega)
  have hb := int_bits (z := e.b) (f := f) (by
    have := hg.b_pos
    have := le_mul_of_one_le_right hg.b_pos.le (show 1 ≤ x none by omega)
    omega)
  rw [entryEnc,length_encProd]
  refine Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (mask_bits lab e.S))) ?_
  rw [length_encProd]
  exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left 2 ha)) hb

include H
theorem extraction_spec (he : Fintype.card E ≤ Fintype.card L)
    (hx : Cone P (real x)) (hp : 0 < x none) (hf : high x E ≤ 2^f) :
    extraction C run (I,f) (Separator.vec lab x) =
    let e := (Decomp.one C lab P s f x).1
    (Separator.vec lab (e.rest x),pack lab e) := by
  have hb : (x none).toNat ≤ 2^f :=
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos mulCap_pos)).trans (Nat.le_of_succ_le hf)
  simp only [extraction,findMask_spec C H he hx hp hb,indicator_spec,H.scale,ray_spec H.same,
    dot_spec,linear_spec]
  rfl

#print axioms extraction_spec
end WTAP.Frontier.Active
