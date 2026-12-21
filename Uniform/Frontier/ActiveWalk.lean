module

public import Uniform.Frontier.ActiveRayTime
public import Uniform.Frontier.ActiveCarry
public import Uniform.Frontier.ActiveBudget

@[expose] public section

/-! The inner loop keeps a point and a stack of tight rows. -/
namespace WTAP.Frontier.Active
open WTAP.Time Decomp Separator Turing.MultiTapeTM ComputableInPolyTime

abbrev Params := Separator.Input × ℕ
abbrev paramsEnc := encProd inputEnc encUnary

def walkBound (p : Params) :=
  2*pointBits (cols p.1) p.2+1 + pointBits (cols p.1) (p.1.1 + 1)

def walkStep (C : KernelBound) (run : Oracle) (p : Params) (s : State Point) :=
  let v := tangent (cols p.1) s.2
  push vectorEnc (walkBound p) (jump run p.1 s.1 v (stepBound C p.1) p.2) s

def findMask (C : KernelBound) (run : Oracle) (I : Separator.Input) (b : ℕ) (x : Point) :=
  select (((walkStep C run (I,rounds C I b))^[cols I] (x,[])).1)

variable (C : KernelBound) {run : Oracle} (ht : Fast run)

theorem walkBound_time : ComputableInPolyTime walkBound paramsEnc encUnary := by
  have p := id' (encIn := paramsEnc)
  have m := cols_time p.fst'
  exact unary_add' (unary_add' (unary_mul' (const 2) (pointBits_time m p.snd')) (const 1))
    (pointBits_time m (unary_add' p.fst'.fst' (const 1)))

include ht
theorem walkStep_time :
    ComputableInPolyTime (fun z : Params × State Point => walkStep C run z.1 z.2)
      (encProd paramsEnc (stateEnc vectorEnc)) (stateEnc vectorEnc) := by
  have p := fst paramsEnc (stateEnc vectorEnc)
  have s := snd paramsEnc (stateEnc vectorEnc)
  have v := tangent_time.comp ((cols_time p.fst').prod s.snd')
  exact push_time vectorEnc (walkBound_time.comp p)
    (jump_time ht p.fst' s.fst' v (stepBound_time C p.fst') p.snd') s

theorem findMask_time {γ : Type} {src : γ ↪ Tape} {I : γ → Separator.Input}
    {b : γ → ℕ} {x : γ → Point}
    (hI : ComputableInPolyTime I src inputEnc)
    (hb : ComputableInPolyTime b src encUnary) (hx : ComputableInPolyTime x src vectorEnc) :
    ComputableInPolyTime (fun z => findMask C run (I z) (b z) (x z)) src Flow.maskEnc := by
  have p := hI.prod (rounds_time C hI hb)
  have g := unary_add' (unary_mul' (const 2) (walkBound_time.comp p)) (const 1)
  have loop := iterateWith_of_bounded_growth (step := walkStep C run) p (cols_time hI)
    (hx.prod (const [])) (walkStep_time C ht) g.polyBounded
    (fun z s => push_bound vectorEnc _ _ s)
  exact select_time.comp loop.fst'

#print axioms findMask_time
end WTAP.Frontier.Active
