module

public import Uniform.Frontier.ActiveInitial
public import Uniform.Frontier.ActiveEmit
public import Uniform.Frontier.ActiveDirect

@[expose] public section

/-!
Run the local solver on the actual input encoding. The denominator,
precision and ambient dimension are read directly from the offer.
No support, vertex or integer witness is supplied to the program.
-/
namespace WTAP.Frontier.Active
open WTAP.Time Decomp Separator Turing.MultiTapeTM ComputableInPolyTime

def solve (C : KernelBound) (run : Oracle) (z : Offer.Data) : Purchase.Output :=
  let x := initial z
  let f := precision z.2.2.1 (z.2.2.2.1+3)
  finish z.2.2.2.2.length x (history C run z.1 f x)

theorem solve_time (C : KernelBound) {run : Oracle} (ht : Fast run) :
    ComputableInPolyTime (solve C run) Offer.dataEnc Purchase.outputEnc := by
  have z := id' (encIn := Offer.dataEnc)
  have w := z.snd'.snd'
  have p := (length_list encIntBin).comp w.snd'.snd'
  have b := unary_add' w.snd'.fst' (const 3)
  have u := w.fst'
  have f := unary_add' (unary_add' b (unary_mul' u (unary_add' u (const 2)))) (const 1)
  exact finish_time.comp (p.prod (initial_time.prod (history_time C ht z.fst' f initial_time)))

#print axioms solve_time
end WTAP.Frontier.Active
