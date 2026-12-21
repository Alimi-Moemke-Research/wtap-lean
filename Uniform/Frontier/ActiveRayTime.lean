module

public import Uniform.Frontier.ActiveRay
public import Uniform.Frontier.ActiveBisect

@[expose] public section

/-! Running time for both signs of the probes and the exact boundary search. -/
namespace WTAP.Frontier.Active
open WTAP.Time Decomp Separator Turing.MultiTapeTM ComputableInPolyTime

variable {γ : Type} {src : γ ↪ Tape} {run : Oracle} {I : γ → Separator.Input}
  {x v : γ → Point} {M f : γ → ℕ}
  (ht : Fast run) (hI : ComputableInPolyTime I src inputEnc)
  (hx : ComputableInPolyTime x src vectorEnc) (hv : ComputableInPolyTime v src vectorEnc)
  (hM : ComputableInPolyTime M src encNat) (hf : ComputableInPolyTime f src encUnary)

include ht hI hx hv hM hf

theorem ray_time :
    ComputableInPolyTime (fun z => ray run (I z) (x z) (v z) (M z) (f z)) src vectorEnc := by
  have sq := intBin_pow.comp ((intBin_natCast.comp hM).prod (const 2))
  have p := fst src encNat
  have i := snd src encNat
  have pass : ComputableInPolyTime (fun z : γ × ℕ =>
      passes run (I z.1) (x z.1) (v z.1) (M z.1) z.2)
      (encProd src encNat) encBool := by
    have q := ht.comp ((hI.comp p).prod (linear_time (hx.comp p) (hv.comp p)
      (sq.comp p) (intBin_natCast.comp i)))
    exact (bool_not.comp (optionIsSome q)).of_enc_eq fun _ => by simp [passes]
  have hi := binary_add' (binary_mul' (binary_pow' hM (const 2)) (intBin_toNat.comp hx.fst'))
    (const 1)
  have cut := bisect_time (test := fun z => passes run (I z) (x z) (v z) (M z)) pass hf hi
  exact optionGetDWithInput (ht.comp (hI.prod (linear_time hx hv sq
    (intBin_natCast.comp (binary_add' cut (const 1))))))
    ((const 1).prod (replicate ((length_list encIntBin).comp hx.snd') (const 0)))

theorem jump_time :
    ComputableInPolyTime (fun z => jump run (I z) (x z) (v z) (M z) (f z)) src
      (encProd vectorEnc vectorEnc) := by
  have plus := ht.comp (hI.prod (linear_time hx hv (intBin_natCast.comp hM) (const 1)))
  have minus := ht.comp (hI.prod (linear_time hx hv (intBin_natCast.comp hM) (const (-1))))
  have row := ray_time ht hI hx hv hM hf
  exact (optionIsSome plus).ite (hx.prod (optionGetDWithInput plus hx))
    ((optionIsSome minus).ite (hx.prod (optionGetDWithInput minus hx))
      ((linear_time hx hv (dot_time hv row) (dot_time hx row)).prod row))

#print axioms jump_time
end WTAP.Frontier.Active
