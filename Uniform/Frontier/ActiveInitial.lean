module

public import Uniform.Frontier.ActiveVectorTime
public import Uniform.Frontier.RealDecompLocal
public import Uniform.Frontier.OfferIncidence

@[expose] public section

/-!
The initial homogeneous point for an offer consists of the capped
original coordinates followed by one residual per edge. Each edge load
sums only over the original columns, before the singleton columns.
-/
namespace WTAP.Frontier.Active
open WTAP.Time Decomp Turing.MultiTapeTM ComputableInPolyTime

def edgeLoad (a : Offer.Data) (e : ℕ) : ℤ :=
  let z := a.2.2.2.2
  ((List.range z.length).map fun i =>
    if (a.1.2.1.getD i []).getD e false then z.getD i 0 else 0).sum

def slack (d w : ℤ) := 6*d - min (6*w) (min (2*d+3*w) (6*d))

def initial (a : Offer.Data) : Point :=
  let d : ℤ := a.2.1
  (6*d,(a.2.2.2.2.map fun t => min (6*d) (6*t)) ++
    (List.range a.1.1).map fun e => slack d (edgeLoad a e))

private theorem min_time {α : Type} {src : α ↪ Tape} {x y : α → ℤ}
    (hx : ComputableInPolyTime x src encIntBin)
    (hy : ComputableInPolyTime y src encIntBin) :
    ComputableInPolyTime (fun z => min (x z) (y z)) src encIntBin := by
  simpa only [min_def,decide_eq_true_eq] using (intBin_le' hx hy).ite hx hy

theorem edgeLoad_time : ComputableInPolyTime (fun a : Offer.Data × ℕ => edgeLoad a.1 a.2)
    (encProd Offer.dataEnc encUnary) encIntBin := by
  have x := fst Offer.dataEnc encUnary
  have e := snd Offer.dataEnc encUnary
  have z := x.snd'.snd'.snd'.snd'
  have p := fst (encProd Offer.dataEnc encUnary) encUnary
  have i := snd (encProd Offer.dataEnc encUnary) encUnary
  have row := listGetDWithInput (x.fst'.snd'.fst'.comp p) i []
  have test := listGetDWithInput row (e.comp p) false
  exact intBin_sum.comp (listTabulate (g := fun a j =>
    if (a.1.1.2.1.getD j []).getD a.2 false then a.1.2.2.2.2.getD j 0 else 0)
    ((length_list encIntBin).comp z) (test.ite (listGetDWithInput (z.comp p) i 0) (const 0)))

theorem initial_time : ComputableInPolyTime initial Offer.dataEnc Separator.vectorEnc := by
  have a := id' (encIn := Offer.dataEnc)
  have d := intBin_natCast.comp a.snd'.fst'
  have m := intBin_mul' (const 6) d
  have orig := mapWithInput
    (f := fun (x : Offer.Data) (t : ℤ) => min (6*(x.2.1 : ℤ)) (6*t))
    a.snd'.snd'.snd'.snd'
    (min_time (m.comp (fst _ _)) (intBin_mul' (const 6) (snd _ _)))
  have x := fst Offer.dataEnc encUnary
  have k := intBin_add' (intBin_mul' (const 2) (d.comp x)) (intBin_mul' (const 3) edgeLoad_time)
  have r := intBin_sub' (m.comp x) (min_time (intBin_mul' (const 6) edgeLoad_time)
    (min_time k (m.comp x)))
  have extra := listTabulate (g := fun (x : Offer.Data) e => slack x.2.1 (edgeLoad x e))
    a.fst'.fst' r
  exact m.prod ((listAppend encIntBin).comp (orig.prod extra))

variable {p n : ℕ} (P : Fin p → Finset (Fin n)) (U : Fin n → Fin n → ℤ)
    (d u b : ℕ) (z : Fin p → ℤ)

theorem edgeLoad_spec (e : Fin n) :
    edgeLoad (Separator.encode (Local.augment P) U finSumFinEquiv.symm (Equiv.refl _),
      d,u,b,List.ofFn z) e.val = ∑ i, if e ∈ P i then z i else 0 := by
  simp only [edgeLoad,Separator.encode,List.length_ofFn]
  rw [← List.sum_ofFn]
  apply congrArg List.sum
  apply Codec.tabulate
  intro i
  have hi : finSumFinEquiv.symm (Fin.castAdd n i) = Sum.inl i :=
    finSumFinEquiv_symm_apply_castAdd i
  erw [Raw.tab_get _ _ (Fin.castAdd n i),hi,Raw.tab_get z]
  by_cases h : e ∈ P i <;> simp [Flow.mask,Local.augment,h]

theorem initial_spec :
    initial (Separator.encode (Local.augment P) U finSumFinEquiv.symm (Equiv.refl _),
      d,u,b,List.ofFn z) = Separator.vec finSumFinEquiv.symm (start P d z) := by
  refine Prod.ext rfl ?_
  rw [Separator.vec,Offer.split_labels (fun i => start P d z (some i))]
  simp only [initial,List.map_ofFn]
  exact congrArg (List.append _) (Codec.tabulate fun e => congrArg (slack d) (edgeLoad_spec P U d u b z e))

#print axioms initial_time
#print axioms initial_spec
end WTAP.Frontier.Active
