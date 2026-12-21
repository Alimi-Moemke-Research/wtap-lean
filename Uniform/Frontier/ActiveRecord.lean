module

public import Uniform.Frontier.ActiveVector

@[expose] public section

/-! Compact history entries used to recover the numerators at the end. -/
namespace WTAP.Frontier.Active
open WTAP.Time Decomp Separator Turing.MultiTapeTM ComputableInPolyTime

abbrev Entry := Tape × ℤ × ℤ
abbrev entryEnc := encProd Flow.maskEnc (encProd encIntBin encIntBin)

def pack {m : ℕ} {L : Type} [DecidableEq L] (lab : Fin m ≃ L) (e : Extract L) : Entry :=
  (mask lab e.S,e.a,e.b)

end WTAP.Frontier.Active
