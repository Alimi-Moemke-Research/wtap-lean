module

public import Run.BatchSpec

@[expose] public section

/-!
For each support point, compute the mask of edges still uncovered.
Sum the cleared support weights at each such edge to obtain the exact
numerator of its miss probability on the current grid.
-/
namespace WTAP.Frontier.Coupling
open WTAP.Time Trimming Turing.MultiTapeTM ComputableInPolyTime

def flags (z : Sharing.Job) : List Tape :=
  z.2.2.2.1.map fun k => (Events.paths z.1).map fun row => Masks.miss row k

theorem flags_time : ComputableInPolyTime flags Sharing.jobEnc Compress.keysEnc := by
  have z := id' (encIn := Sharing.jobEnc)
  have p := fst Sharing.jobEnc Compress.keyEnc
  have k := snd Sharing.jobEnc Compress.keyEnc
  have a := mapWithInput
    (f := fun (q : Sharing.Job × Tape) row => Masks.miss row q.2)
    (Events.paths_time.comp p.fst')
    (Masks.miss_time.comp ((snd _ _).prod (k.comp (fst _ _))))
  exact mapWithInput (f := fun (q : Sharing.Job) k => (Events.paths q.1).map fun row => Masks.miss row k)
    z.snd'.snd'.snd'.fst' a

def missNum (z : Sharing.Job) (e : ℕ) : ℕ :=
  ((List.range z.2.2.2.2.length).map fun i =>
    if ((flags z).getD i []).getD e false then Codec.numerator z.2.2.1 (z.2.2.2.2.getD i 0)
    else 0).sum

def missNums (z : Sharing.Job) : List ℕ :=
  (List.range (edges z.1.1)).map (missNum z)

private theorem missNum_time : ComputableInPolyTime (fun z : Sharing.Job × ℕ => missNum z.1 z.2)
    (encProd Sharing.jobEnc encUnary) encNat := by
  have z := fst Sharing.jobEnc encUnary
  have p := fst (encProd Sharing.jobEnc encUnary) encUnary
  have i := snd (encProd Sharing.jobEnc encUnary) encUnary
  have w := z.snd'.snd'.snd'.snd'
  have r := listGetDWithInput (flags_time.comp p.fst') i []
  have h := listGetDWithInput r p.snd' false
  have a := Codec.numerator_time (z.snd'.snd'.fst'.comp p) (listGetDWithInput (w.comp p) i 0)
  exact binary_sum.comp (listTabulate (g := fun (z : Sharing.Job × ℕ) i =>
    if ((flags z.1).getD i []).getD z.2 false then
      Codec.numerator z.1.2.2.1 (z.1.2.2.2.2.getD i 0) else 0)
    ((length_list encRat).comp w) (h.ite a (const 0)))

theorem missNums_time : ComputableInPolyTime missNums Sharing.jobEnc (encList encNat) :=
  listTabulate (g := missNum) (edges_time (id' (encIn := Sharing.jobEnc)).fst'.fst') missNum_time

noncomputable section
open scoped Classical
open Finset

variable {I : Input} {D : Law (RealPiece I)} {t : Compress.Table}

def misses (u : Codec.View (realOrder I) D t) (i : Fin D.support.card) :=
  univ.filter (fun e => (u.order i).val ∈ Orders.missing D (Trace.path I) e)

variable (I : Input) (v : Raw.Vertices I) {D : Law (RealPiece I)} {t : Compress.Table}
    (u : Codec.View (realOrder I) D t) (d : ℕ)

theorem flags_spec : flags (context I.raw,v.val,d,t) =
    List.ofFn (fun i => Flow.mask (Equiv.refl _) (misses u i)) := by
  change t.1.map (fun k => (Events.paths (context I.raw)).map fun row => Masks.miss row k) = _
  rw [u.keys,Events.paths_spec,Codec.rows,
    Raw.ofFn_outLab (Codec.incidence (realOrder I) (Geometry.path (Events.pieceArms I))),List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply,List.map_ofFn,Flow.mask,Equiv.refl_symm,Equiv.refl_apply]
  apply congrArg List.ofFn
  funext e
  apply Bool.eq_iff_iff.mpr
  have hp := Codec.mem_support.mp (u.order i).property
  simp only [Function.comp_apply,decide_eq_true_eq,misses,Orders.missing,absent,mem_filter,
    mem_univ,true_and,hp,← Codec.hit (realOrder I) (Trace.path I) e (u.order i).val]
  simp [Trace.path]

include u in
theorem missNums_spec (hd : Codec.common t.2 ∣ d) (e : Fin I.e) :
    (((missNums (context I.raw,v.val,d,t)).getD e.val 0 : ℕ) : ℝ) =
      d * D.miss (Trace.path I) e := by
  let z : Sharing.Job := (context I.raw,v.val,d,t)
  have he : edges z.1.1 = I.e := edges_eq I
  change ((missNums z).getD e.val 0 : ℝ) = _
  rw [missNums,he,Codec.tabulate (g := fun j : Fin I.e => missNum z j.val) (fun _ => rfl),
    Raw.tab_get,missNum,show z.2.2.2.2.length = D.support.card from u.len]
  let a := fun i : Fin D.support.card => if (u.order i).val ∈ Orders.missing D (Trace.path I) e
    then Sharing.weight I u d i else 0
  rw [Codec.tabulate (g := a) (by
    intro i
    rw [show flags z = _ from flags_spec I v u d,Raw.tab_get]
    simp only [Flow.mask,Raw.tab_get,Equiv.refl_symm,Equiv.refl_apply,decide_eq_true_eq,
      misses,mem_filter,mem_univ,true_and]
    rfl),List.sum_ofFn,Nat.cast_sum,← JointBuy.missed_sum u.order (Trace.path I) e,
    JointBuy.missed,sum_filter,mul_sum]
  apply sum_congr rfl
  intro i _
  simp [a,← Sharing.weight_eq I u d hd,mul_ite]

#print axioms flags_time
#print axioms flags_spec
#print axioms missNums_time
#print axioms missNums_spec
end
end WTAP.Frontier.Coupling
