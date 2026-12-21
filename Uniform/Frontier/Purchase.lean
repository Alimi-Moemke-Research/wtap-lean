module

public import Uniform.Frontier.RealDecompFaceApex
public import Uniform.Frontier.OfferCore

@[expose] public section

/-!
Interface to the local solver. Only the integer denominator and the
weighted masks of the original fresh pieces leave the solver.
-/
namespace WTAP.Frontier.Purchase
open WTAP.Time Turing.MultiTapeTM

abbrev Output := ℕ × List (Tape × ℤ)
abbrev outputEnc := encProd encNat (encList (encProd Compress.keyEnc encIntBin))
abbrev Solver := Offer.Data → Output

noncomputable def code {p : ℕ} (Q : Decomp.Choice (Fin p)) : Output :=
  (Q.denom,Q.entries.map fun r => (mask (outLab p) r.1,r.2))

end WTAP.Frontier.Purchase
