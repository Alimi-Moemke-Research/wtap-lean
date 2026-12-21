module

public import Uniform.Frontier.ActiveVector

@[expose] public section

/-! Polynomial cost of the signed arithmetic and active matrix construction. -/
namespace WTAP.Frontier.Active
open WTAP.Time Decomp Separator Turing.MultiTapeTM ComputableInPolyTime
open Cslib.LinearAlgebra
open scoped Cslib.LinearAlgebra.RatTable

variable {γ : Type} {src : γ ↪ Tape} {x y : γ → Point} {a b : γ → ℤ}

theorem linear_time (hx : ComputableInPolyTime x src vectorEnc)
    (hy : ComputableInPolyTime y src vectorEnc)
    (hb : ComputableInPolyTime b src encIntBin)
    (ha : ComputableInPolyTime a src encIntBin) :
    ComputableInPolyTime (fun z => linear (x z) (y z) (b z) (a z)) src vectorEnc := by
  have p := fst src encUnary
  have i := snd src encUnary
  have head := intBin_sub' (intBin_mul' hb hx.fst') (intBin_mul' ha hy.fst')
  exact head.prod (listTabulate (g := fun z j =>
      b z * (x z).2.getD j 0 - a z * (y z).2.getD j 0)
    ((length_list encIntBin).comp hx.snd')
    (intBin_sub' (intBin_mul' (hb.comp p) (listGetDWithInput (hx.snd'.comp p) i 0))
      (intBin_mul' (ha.comp p) (listGetDWithInput (hy.snd'.comp p) i 0))))

theorem dot_time (hx : ComputableInPolyTime x src vectorEnc)
    (hr : ComputableInPolyTime y src vectorEnc) :
    ComputableInPolyTime (fun z => dot (x z) (y z)) src encIntBin := by
  have p := fst src encUnary
  have i := snd src encUnary
  exact intBin_add' (intBin_mul' hr.fst' hx.fst') (intBin_sum.comp
    (listTabulate (g := fun z j => (y z).2.getD j 0 * (x z).2.getD j 0)
      ((length_list encIntBin).comp hx.snd')
      (intBin_mul' (listGetDWithInput (hr.snd'.comp p) i 0)
        (listGetDWithInput (hx.snd'.comp p) i 0))))

theorem matrix_time : ComputableInPolyTime (fun z : ℕ × List Point => matrix z.1 z.2)
    (encProd encUnary rowsEnc) RatTable.enc := by
  unfold rowsEnc vectorEnc
  polytime [matrix]

theorem tangent_time : ComputableInPolyTime (fun z : ℕ × List Point => tangent z.1 z.2)
    (encProd encUnary rowsEnc) vectorEnc := by
  exact (const 0).prod (listTabulate (g := fun (z : ℕ × List Point) i =>
    (kernel (matrix z.1 z.2)).getD i 0) (fst _ _)
      (listGetDWithInput ((kernel_time.comp matrix_time).comp (fst _ _)) (snd _ _) 0))

theorem select_time : ComputableInPolyTime select vectorEnc Flow.maskEnc :=
  (map (intBin_lt' (const 0) id')).comp (snd _ _)

theorem indicator_time : ComputableInPolyTime indicator Flow.maskEnc vectorEnc :=
  (const 1).prod (map ((id' (encIn := encBool)).ite (const 1) (const 0)))

#print axioms tangent_time
end WTAP.Frontier.Active
