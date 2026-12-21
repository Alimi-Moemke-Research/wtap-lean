module

public import Uniform.Frontier.ActiveWalk
public import Uniform.Frontier.ActiveRecord

@[expose] public section

/-!
The outer loop stores the reverse ordered list of extractions. Each
extraction records one incidence vector and two integers. Products of
the scaling factors can be recovered after the iteration.
-/
namespace WTAP.Frontier.Active
open WTAP.Time Decomp Separator Turing.MultiTapeTM ComputableInPolyTime

def extraction (C : KernelBound) (run : Oracle) (p : Params) (x : Point) : Point × Entry :=
  let S := findMask C run p.1 p.2 x
  let v := indicator S
  let r := ray run p.1 x v (scaleBound p.1) p.2
  let a := dot x r
  let b := dot v r
  (linear x v b a,S,a,b)

def passBound (p : Params) :=
  2*pointBits (cols p.1) p.2+1 + (2*(3*cols p.1)+1+(2*(p.2+2)+1+(p.2+2)))

def passStep (C : KernelBound) (run : Oracle) (p : Params) (s : State Entry) :=
  if decide (0 < s.1.1) then push entryEnc (passBound p) (extraction C run p s.1) s else s

def history (C : KernelBound) (run : Oracle) (I : Separator.Input) (f : ℕ) (x : Point) :=
  ((passStep C run (I,f))^[cols I+1] (x,[])).2

variable (C : KernelBound) {run : Oracle}

theorem passBound_time : ComputableInPolyTime passBound paramsEnc encUnary := by
  have p := id' (encIn := paramsEnc)
  have m := cols_time p.fst'
  have len := unary_add' p.snd' (const 2)
  exact unary_add' (unary_add' (unary_mul' (const 2) (pointBits_time m p.snd')) (const 1))
    (unary_add' (unary_add' (unary_mul' (const 2) (unary_mul' (const 3) m)) (const 1))
      (unary_add' (unary_add' (unary_mul' (const 2) len) (const 1)) len))

theorem passStep_bound (p : Params) (s : State Entry) :
    (stateEnc entryEnc (passStep C run p s)).length ≤
      (stateEnc entryEnc s).length + (2*passBound p+1) := by
  rw [passStep]
  split
  · exact push_bound _ _ _ _
  · omega

variable (ht : Fast run)
include ht
theorem extraction_time :
    ComputableInPolyTime (fun z : Params × Point => extraction C run z.1 z.2)
      (encProd paramsEnc vectorEnc) (encProd vectorEnc entryEnc) := by
  have p := fst paramsEnc vectorEnc
  have x := snd paramsEnc vectorEnc
  have S := findMask_time C ht p.fst' p.snd' x
  have v := indicator_time.comp S
  have r := ray_time ht p.fst' x v (scaleBound_time p.fst') p.snd'
  have a := dot_time x r
  have b := dot_time v r
  exact (linear_time x v b a).prod (S.prod (a.prod b))

theorem passStep_time :
    ComputableInPolyTime (fun z : Params × State Entry => passStep C run z.1 z.2)
      (encProd paramsEnc (stateEnc entryEnc)) (stateEnc entryEnc) := by
  have p := fst paramsEnc (stateEnc entryEnc)
  have s := snd paramsEnc (stateEnc entryEnc)
  have pair := (extraction_time C ht).comp (p.prod s.fst')
  exact (intBin_lt' (const 0) s.fst'.fst').ite
    (push_time entryEnc (passBound_time.comp p) pair s) s

theorem history_time {γ : Type} {src : γ ↪ Tape} {I : γ → Separator.Input}
    {f : γ → ℕ} {x : γ → Point}
    (hI : ComputableInPolyTime I src inputEnc)
    (hf : ComputableInPolyTime f src encUnary) (hx : ComputableInPolyTime x src vectorEnc) :
    ComputableInPolyTime (fun z => history C run (I z) (f z) (x z)) src
      (encList entryEnc) := by
  have p := hI.prod hf
  have g := unary_add' (unary_mul' (const 2) (passBound_time.comp p)) (const 1)
  have loop := iterateWith_of_bounded_growth (step := passStep C run) p
    (unary_add' (cols_time hI) (const 1)) (hx.prod (const []))
    (passStep_time C ht) g.polyBounded (fun z s => passStep_bound C (I z,f z) s)
  exact loop.snd'

#print axioms history_time
end WTAP.Frontier.Active
