module

public import Uniform.Frontier.Fork
public import Uniform.Frontier.ParentTime

@[expose] public section


/-!
Cost of fork selection. Only addresses are unary. All heavy-edge and
bin comparisons use binary products and the common denominator.
-/
namespace WTAP.Frontier.Selection
open WTAP.Time ScheduleData Trimming Turing.MultiTapeTM ComputableInPolyTime

variable {γ : Type} {src : γ ↪ Tape} {d q v e : γ → ℕ} {x : γ → Context}

theorem index_time (hd : ComputableInPolyTime d src encNat)
    (hq : ComputableInPolyTime q src encNat) :
    ComputableInPolyTime (fun z => index (d z) (q z)) src encUnary := by
  have p := fst src encUnary
  have b := unary_to_binary.comp (snd src encUnary)
  have a := binary_add' (const 16) b
  have u := binary_mul' a (hd.comp p)
  have w := binary_mul' (binary_add' a (const 1)) (hd.comp p)
  have t := binary_mul' (const 32) (hq.comp p)
  exact first_time (f := fun z => inside (d z) (q z)) (const 16) (const 0)
    (bool_and.comp ((binary_le' u t).prod (binary_le' t w)))

variable (hx : ComputableInPolyTime x src contextEnc) (hv : ComputableInPolyTime v src encUnary)
    (he : ComputableInPolyTime e src encUnary)

include hx
include hv
include he in
theorem load_time : ComputableInPolyTime (fun z => load (x z) (v z) (e z)) src encNat :=
  ((arc_time hx he).fst'.decide_eq' hv).ite
    (counts_time he hv hx.snd'.snd').snd'.snd' (const 0)

theorem winner_time : ComputableInPolyTime (fun z => winner (x z) (v z)) src encUnary := by
  have p := fst src encUnary
  have m := load_time (hx.comp p) (hv.comp p) (snd _ _)
  have n := edges_time hx.fst'
  exact first_time (f := fun z i => decide ((x z).2.1 < 2 * load (x z) (v z) i)) n n
    (binary_lt' (hx.snd'.fst'.comp p) (binary_mul' (const 2) m))

include he
theorem fork_time : ComputableInPolyTime (fun z => fork (x z) (v z) (e z)) src curveEnc := by
  have j := winner_time hx hv
  have b := index_time hx.snd'.fst' (load_time hx hv j)
  have t := unary_lt.comp (j.prod (edges_time hx.fst'))
  have u := listGetDWithInput (encA := curveEnc) (const heavy) b []
  have w := listGetDWithInput (encA := curveEnc) (const light) b []
  exact t.ite ((he.decide_eq' j).ite u w) (const Branch.pBase)

#print axioms fork_time
end WTAP.Frontier.Selection
