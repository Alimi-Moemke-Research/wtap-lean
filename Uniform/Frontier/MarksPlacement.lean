module

public import Uniform.Frontier.MarksBatch
public import Uniform.Frontier.PlacementSpec

@[expose] public section

/-!
Run both priority orders for each piece, then refine the resulting
placements simultaneously. Denominator and old atom masses are shared
across the piece list. Each piece supplies two unary rank vectors and
one binary profile.
-/
namespace WTAP.Frontier.Marks
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Request := List ℕ × List ℕ × List ℕ
abbrev Problem := ℕ × List ℕ × List Request
abbrev requestEnc := encProd Raw.scoresEnc (encProd Raw.scoresEnc rowEnc)
abbrev problemEnc := encProd encNat (encProd rowEnc (encList requestEnc))

def arrange (w : Problem) : Batch :=
  (w.2.1,w.2.2.map fun t => Placement.run (w.1,w.2.1,t))

def program := batch ∘ arrange

private theorem arrange_time_of (f : Placement.Data → List (List ℕ))
    (hf : ComputableInPolyTime f Placement.dataEnc (encList rowEnc)) :
    ComputableInPolyTime (fun w : Problem => (w.2.1,w.2.2.map fun t => f (w.1,w.2.1,t)))
      problemEnc batchEnc := by
  have w := id' (encIn := problemEnc)
  have v := fst problemEnc requestEnc
  exact w.snd'.fst'.prod (mapWithInput
    (f := fun z t => f (z.1,z.2.1,t)) w.snd'.snd'
    (hf.comp (v.fst'.prod (v.snd'.fst'.prod (snd _ _)))))

theorem arrange_time : ComputableInPolyTime arrange problemEnc batchEnc :=
  arrange_time_of Placement.run Placement.run_time

theorem program_time : ComputableInPolyTime program problemEnc (encList (encList cellEnc)) :=
  batch_time.comp arrange_time

variable {n p : ℕ} (d : ℕ) (x : Fin n → ℕ)
    (k l : Fin p → Fin n → ℕ) (t : Fin p → Branch.Row)

def problem : Problem :=
  (d,List.ofFn x,List.ofFn fun a => (List.ofFn (k a),List.ofFn (l a),Branch.profile (t a)))

def placements (a : Fin p) := Placement.numerators d x (k a) (l a) (t a)

theorem arrange_spec :
    arrange (problem d x k l t) = encode x (placements d x k l t) := by
  rw [arrange,problem,List.map_ofFn]
  refine Prod.ext rfl (congrArg List.ofFn (funext fun a => ?_))
  exact Placement.run_eq d x (k a) (l a) (t a)

theorem program_spec :
    program (problem d x k l t) = List.ofFn fun i => run (atom x (placements d x k l t) i) := by
  rw [program,Function.comp_apply,arrange_spec,batch_spec]

theorem program_correct (hd : 0 < d) (hx : ∑ i, x i = d) (hdv : 24 ∣ d)
    (hk : ∀ a, Function.Injective (k a)) (hl : ∀ a, Function.Injective (l a)) :
    ∃ Q : Fin p → Fin n → Fin 24 → ℕ, program (problem d x k l t) = batch (encode x Q) ∧
      ∀ a, Placement.Valid d x (k a) (l a) (t a) (Q a) := by
  refine ⟨placements d x k l t,?_,fun a =>
    Placement.numerators_spec hd hdv x (k a) (l a) hx (hk a) (hl a) (t a)⟩
  rw [program,Function.comp_apply,arrange_spec]

#print axioms program_correct
#print axioms program_time
#print axioms program_spec
end WTAP.Frontier.Marks
