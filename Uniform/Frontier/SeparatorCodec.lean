module

public import Uniform.Frontier.SeparatorDirect

@[expose] public section

/-!
The bit masks for parity supports, completed columns, and inverse row
operations agree with the abstract signed matrix under any enumeration.
-/
namespace WTAP.Frontier.Separator
open Finset WTAP.Local.Separation WTAP.Local.Signed WTAP.Time.Decomp
open scoped Classical

variable {E L : Type} {n : ℕ} [LinearOrder E] [Fintype E] (ed : Fin n ≃ E)

theorem oddBit_spec (z : ℤ) : oddBit z = decide (Odd z) := by
  simp only [oddBit,Nat.testBit_zero,← Nat.odd_iff,Int.natAbs_odd]

theorem complete_spec (a : E → ℤ) :
    complete (List.ofFn fun i => a (ed i)) =
      Flow.mask (vertex ed) (extend (oddSet a)) := by
  have he : (List.ofFn fun i => a (ed i)).map oddBit = Flow.mask ed.symm (oddSet a) := by
    simp [Flow.mask,List.map_ofFn,oddBit_spec,Function.comp_def,oddSet]
  simp only [complete,he,ParityCut.count_mask]
  have hn : (vertex ed).symm 0 = none := rfl
  have hs (i : Fin n) : (vertex ed).symm i.succ = some (ed i) := rfl
  unfold Flow.mask
  rw [List.ofFn_succ]
  by_cases h : Odd (oddSet a).card <;>
    simp [extend,h,Nat.testBit_zero,← Nat.odd_iff,hn,hs]

theorem maskedSum_spec (S : Finset E) (a : E → ℤ) :
    maskedSum (Flow.mask ed.symm S) (List.ofFn fun i => a (ed i)) = ∑ e ∈ S, a e := by
  have he : (List.range (Flow.mask ed.symm S).length).map
      (fun j => if (Flow.mask ed.symm S).getD j false then
        (List.ofFn fun i => a (ed i)).getD j 0 else 0) =
      List.ofFn fun i => if ed i ∈ S then a (ed i) else 0 := by
    rw [show (Flow.mask ed.symm S).length = n from List.length_ofFn]
    apply Codec.tabulate
    intro i
    simp [Flow.mask]
  rw [maskedSum,he,List.sum_ofFn,ed.sum_comp (fun e => if e ∈ S then a e else 0)]
  simp [sum_ite_mem]

omit [Fintype E] [LinearOrder E] in
theorem column_spec (U : E → E → ℤ) (i : Fin n) :
    column (List.ofFn fun j => List.ofFn fun k => U (ed j) (ed k)) i.val =
      List.ofFn fun j => U (ed j) (ed i) := by
  simp [column,List.map_ofFn,Function.comp_def]

theorem shore_spec (W : Finset (Option E)) :
    shore n (Flow.mask (vertex ed) W) = Flow.mask ed.symm (side W) := by
  apply Codec.tabulate
  intro i
  have hn : (Flow.mask (vertex ed) W).getD 0 false = decide (none ∈ W) :=
    Flow.mask_get (vertex ed) W none
  have hs : (Flow.mask (vertex ed) W).getD (i.val+1) false = decide (some (ed i) ∈ W) := by
    simpa using Flow.mask_get (vertex ed) W (some (ed i))
  rw [hn,hs]
  by_cases h : none ∈ W <;> simp [h,side]

variable (P : L → Finset E) (U : E → E → ℤ) [Fintype L] [DecidableEq L]
    (lab : Fin (Fintype.card L) ≃ L)

omit [DecidableEq L] in
theorem recover_spec (W : Finset (Option E)) :
    recover (encode P U lab ed) (Flow.mask (vertex ed) W) =
      Flow.mask ed.symm (decode U W) := by
  simp only [recover,encode,shore_spec]
  apply Codec.tabulate
  intro i
  rw [column_spec,maskedSum_spec ed (side W) (fun v => U v (ed i)),oddBit_spec]
  simp [decode,parityRows]

omit [Fintype E] in
theorem oddVector_spec (B : Finset E) (hb : Odd B.card) :
    oddVector (encode P U lab ed) (Flow.mask ed.symm B) =
      row P lab (oddRow L B hb) := by
  apply Prod.ext
  · simp [oddVector,row,oddRow,evalZ,ParityCut.count_mask]
  · simp only [oddVector,encode,List.map_ofFn,row,Function.comp_def]
    congr 1
    funext j
    rw [ParityCut.inside_mask,ParityCut.count_mask]
    simp [signed,coeffD,oddRow,rounded,coeff,Nat.testBit_zero,Nat.odd_iff]

#print axioms complete_spec
#print axioms recover_spec
#print axioms oddVector_spec
end WTAP.Frontier.Separator
