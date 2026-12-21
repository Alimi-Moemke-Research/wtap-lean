module

public import Uniform.Frontier.ActiveVectorTime

@[expose] public section

/-!
Run bisection on binary endpoints for a unary number of rounds.
All intermediate endpoints remain between zero and the supplied upper bound,
even if the separator has no semantic guarantees.
-/
namespace WTAP.Frontier.Active
open WTAP.Time Decomp Separator Turing.MultiTapeTM ComputableInPolyTime

abbrev intervalEnc := encProd encNat encNat

def bisectStep (test : ℕ → Bool) (p : ℕ × ℕ) : ℕ × ℕ :=
  let m := (p.1+p.2)/2
  if test m then (m,p.2) else (p.1,m)

theorem bisectStep_spec (test : ℕ → Bool) (f l h : ℕ) :
    ((bisectStep test)^[f] (l,h)).1 = (Decomp.bisect test f l h).1 := by
  induction f generalizing l h with
  | zero => rfl
  | succ f ih =>
    rw [Function.iterate_succ_apply,Decomp.bisect]
    simp only [bisectStep]
    split <;> apply ih

theorem interval_bound (test : ℕ → Bool) (f h : ℕ) :
    (intervalEnc ((bisectStep test)^[f] (0,h))).length ≤ 3 * h.size + 1 := by
  have inv : ((bisectStep test)^[f] (0,h)).1 ≤ h ∧ ((bisectStep test)^[f] (0,h)).2 ≤ h := by
    induction f with
    | zero => exact ⟨Nat.zero_le _,le_rfl⟩
    | succ f ih =>
      rw [Function.iterate_succ_apply']
      generalize (bisectStep test)^[f] (0,h) = p at *
      simp only [bisectStep]
      split <;> simp only <;> omega
  have h₁ := Nat.size_le_size inv.1
  have h₂ := Nat.size_le_size inv.2
  simp only [intervalEnc,length_encProd,encNat_apply,Nat.size_eq_bits_len] at h₁ h₂ ⊢
  omega

variable {γ : Type} {src : γ ↪ Tape} {test : γ → ℕ → Bool} {h f : γ → ℕ}

theorem bisect_time (ht : ComputableInPolyTime (fun z : γ × ℕ => test z.1 z.2)
      (encProd src encNat) encBool)
    (hf : ComputableInPolyTime f src encUnary) (hh : ComputableInPolyTime h src encNat) :
    ComputableInPolyTime (fun i => (Decomp.bisect (test i) (f i) 0 (h i)).1) src encNat := by
  have p := snd src intervalEnc
  have m := binary_div' (binary_add' p.fst' p.snd') (const 2)
  have st : ComputableInPolyTime (fun z : γ × (ℕ × ℕ) => bisectStep (test z.1) z.2)
      (encProd src intervalEnc) intervalEnc :=
    (ht.comp ((fst _ _).prod m)).ite (m.prod p.snd') (p.fst'.prod m)
  have hb := unary_add' (unary_mul' (const 3) (binary_size.comp hh)) (const 1)
  have hl := iterateWith (step := fun z => bisectStep (test z)) id' hf
    ((const 0).prod hh) st hb.polyBounded (fun z i _ => interval_bound (test z) i (h z))
  simpa only [bisectStep_spec] using hl.fst'

#print axioms bisect_time
end WTAP.Frontier.Active
