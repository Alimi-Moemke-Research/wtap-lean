module

public import Uniform.Frontier.ActiveVectorTime

@[expose] public section

/-! Integer magnitudes and precisions for the two nested searches. -/
namespace WTAP.Frontier.Active
open WTAP.Time Decomp Separator Turing.MultiTapeTM ComputableInPolyTime

def cols (I : Separator.Input) := I.2.1.length
def scaleBound (I : Separator.Input) := 1 + cols I * (I.1 + 1)
def exponent (C : KernelBound) (I : Separator.Input) := width C (matrixBits (cols I) I.1)
def stepBound (C : KernelBound) (I : Separator.Input) := scaleBound I * 2^exponent C I
def rounds (C : KernelBound) (I : Separator.Input) (b : ℕ) :=
  b + (cols I+1 + exponent C I)*(cols I+2) + 1

variable {γ : Type} {src : γ ↪ Tape} {I : γ → Separator.Input}
  (C : KernelBound) (hI : ComputableInPolyTime I src inputEnc)

include hI

theorem cols_time : ComputableInPolyTime (fun z => cols (I z)) src encUnary :=
  (length_list Flow.maskEnc).comp hI.snd'.fst'

theorem scaleBound_time : ComputableInPolyTime (fun z => scaleBound (I z)) src encNat :=
  unary_to_binary.comp (unary_add' (const 1)
    (unary_mul' (cols_time hI) (unary_add' hI.fst' (const 1))))

theorem exponent_time : ComputableInPolyTime (fun z => exponent C (I z)) src encUnary := by
  have n := cols_time hI
  have pre := unary_add' (unary_mul' (const 2) n) (const 1)
  have size := unary_add' (unary_mul' (const 2) (unary_add' hI.fst' (const 1))) (const 4)
  have row := unary_mul' n (unary_add' (unary_mul' (const 2) size) (const 1))
  have table := unary_mul' n (unary_add' (unary_mul' (const 2) row) (const 1))
  have b := unary_add' pre (unary_add' pre table)
  exact unary_mul' (const C.c) ((unary_pow C.d).comp (unary_add' b (const 1)))

theorem stepBound_time : ComputableInPolyTime (fun z => stepBound C (I z)) src encNat :=
  binary_mul' (scaleBound_time hI) (binary_pow' (const 2) (exponent_time C hI))

theorem rounds_time {b : γ → ℕ} (hb : ComputableInPolyTime b src encUnary) :
    ComputableInPolyTime (fun z => rounds C (I z) (b z)) src encUnary := by
  have n := cols_time hI
  have extra := unary_add' (unary_add' n (const 1)) (exponent_time C hI)
  exact unary_add' (unary_add' hb (unary_mul' extra (unary_add' n (const 2)))) (const 1)

#print axioms stepBound_time
#print axioms rounds_time
end WTAP.Frontier.Active
