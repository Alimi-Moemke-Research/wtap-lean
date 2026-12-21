module

public import Uniform.Frontier.Cleared
public import Uniform.Frontier.TraceCompression

@[expose] public section

/-!
Interface of a single vertex visit. The code is total on arbitrary
encodings. Its semantic guarantees and the additive bound on denominator
bits are needed only at admissible states of a genuine input.
-/
namespace WTAP.Frontier.History
open WTAP.Time Trimming Turing.MultiTapeTM

abbrev Visit := Context → Allocation.Prepared → ℕ → Compress.Table → Compress.Table
abbrev Args := Context × Allocation.Prepared × ℕ × Compress.Table
abbrev argsEnc := encProd contextEnc
  (encProd Allocation.preparedEnc (encProd encUnary Compress.tableEnc))
abbrev Bill := Context → Allocation.Prepared → ℕ

def Fast (f : Visit) : Prop :=
  ComputableInPolyTime (fun a : Args => f a.1 a.2.1 a.2.2.1 a.2.2.2)
    argsEnc Compress.tableEnc

def Affordable (cost : Bill) : Prop :=
  ComputableInPolyTime (fun a : Context × Allocation.Prepared => cost a.1 a.2)
    (encProd contextEnc Allocation.preparedEnc) encUnary

def Advances (f : Visit) (cost : Bill) (I : Input) (z : Allocation.Prepared)
    (g : ℝ) (Φ : Trace.Gain I) (w : Trace.Weights I) : Prop :=
  ∀ {i : ℕ} {D : Trace.State I} {t : Compress.Table},
    i < I.N → Codec.View (realOrder I) D t → Uses D (Trace.allow I i) →
    D.support.card ≤ 1 + Fintype.card (RealPiece I) + I.e →
    let u := f (context I.raw) z i t
    digits (Codec.common u.2) ≤ digits (Codec.common t.2) + cost (context I.raw) z ∧
    ∃ Q : Trace.State I, Nonempty (Codec.View (realOrder I) Q u) ∧
      Trace.Step I g Φ w i D Q ∧ Q.support.card ≤ 1 + Fintype.card (RealPiece I) + I.e

end WTAP.Frontier.History
