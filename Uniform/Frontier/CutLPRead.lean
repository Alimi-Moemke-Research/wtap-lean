module

public import Uniform.Frontier.CutLPCompile

@[expose] public section


/-!
A successful homogeneous solve gives a vector in physical column order.
Divide the link block by the leading coordinate and discard the other blocks.
-/
namespace WTAP.Frontier.CutLP
open Turing.MultiTapeTM ComputableInPolyTime

def readSolution (a : CostData × (Bool × List ℚ)) : Bool × List ℚ :=
  let xs := a.2.2
  if a.2.1 then (true, ((xs.drop 1).take a.1.2.length).map (fun q => q / xs.getD 0 0))
  else (false, [])

theorem readSolution_time : ComputableInPolyTime readSolution
    (encProd costDataEnc (encProd encBool (encList encRat))) (encProd encBool (encList encRat)) := by
  have a := id' (encIn := encProd costDataEnc (encProd encBool (encList encRat)))
  have l := (length_list encNat).comp a.fst'.snd'
  have xs := a.snd'.snd'
  have links := listTakeWithInput (listDropWithInput xs (const 1)) l
  have t := listGetDWithInput xs (const 0) 0
  have v := mapWithInput (f := fun z q => q / z.2.2.getD 0 0) links
    (rat_div.comp ((snd _ _).prod (t.comp (fst _ _))))
  exact a.snd'.fst'.ite ((const true).prod v) (const (false, []))

theorem readSolution_true (z : CostData) {l e : ℕ} (q : Col (Fin l) (Fin e) → ℚ)
    (h : z.2.length = l) : readSolution (z,(true,(cols l e).map q)) =
      (true, List.ofFn (fun i => q (link i) / q unit)) := by
  obtain ⟨tail, hq⟩ := cols_prefix q
  rw [hq]
  simp [readSolution, h, List.map_ofFn, Function.comp_def]

theorem readSolution_false (z : CostData) : readSolution (z,(false,[])) = (false,[]) := rfl

#print axioms readSolution_time
#print axioms readSolution_true
#print axioms readSolution_false
end WTAP.Frontier.CutLP
