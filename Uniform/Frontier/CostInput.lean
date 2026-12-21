module

public import Uniform.Frontier.Parse

@[expose] public section


/-!
The objective tape uses the v2 fields from RationalInput and the output
predicate from RationalCost. A coefficient consists of its numerator and
denominator, with no bound on their binary lengths. The decoder leaves
the suffix available for a packed distribution.
-/
namespace WTAP.Time.Selection.Rational
open Finset
variable {n : ℕ}

def encode (c : Fin n → ℚ) : Tape :=
  concat fun j => field (c j).num.natAbs ++ field (c j).den

def solution (I : Input) (c : Fin I.l → ℚ) (y : Tape) : Prop :=
  ∃ S, y = mask (outLab I.l) S ∧ Undirected.Augments I.T I.ends S ∧
    (∑ j ∈ S, (c j:ℝ)) ≤ 93333/50000 * ∑ j, (c j:ℝ) * (I.r j : ℝ)

end WTAP.Time.Selection.Rational

namespace WTAP.Frontier.Cost
open WTAP.Time WTAP.Time.Selection.Rational Raw Turing.MultiTapeTM ComputableInPolyTime

def coefficient : Reader ℚ := fun _ x =>
  let a := integer x
  let b := integer a.2
  ((a.1 : ℚ) / b.1,b.2)

def costs (n : ℕ) (x : Tape) := many coefficient 0 n x

theorem coefficient_read (q : ℚ) (hq : 0 ≤ q) (x : Tape) :
    coefficient 0 (field q.num.natAbs ++ field q.den ++ x) = (q,x) := by
  have hn : (q.num.natAbs : ℚ) = q.num := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)]
  simp only [coefficient,List.append_assoc,integer_field,hn,Rat.num_div_den]

theorem costs_read {n : ℕ} (c : Fin n → ℚ) (hc : ∀ i, 0 ≤ c i) (x : Tape) :
    costs n (encode c ++ x) = (List.ofFn c,x) :=
  many_read coefficient 0 (fun j => field (c j).num.natAbs ++ field (c j).den) c
    (fun j => coefficient_read (c j) (hc j)) x

theorem coefficient_time : Costed coefficient encRat := by
  have a := integer_time.comp (snd encUnary encBits)
  have b := integer_time.comp a.snd'
  have q := rat_div.comp ((rat_natCast.comp a.fst').prod (rat_natCast.comp b.fst'))
  exact q.prod b.snd'

theorem costs_time : ComputableInPolyTime (fun z : ℕ × Tape => costs z.1 z.2)
    recordEnc (encProd (encList encRat) encBits) :=
  many_time coefficient_time (fun _ x => (integer_length _).trans (integer_length x))
    (const 0) (fst _ _) (snd _ _)

#print axioms costs_time
#print axioms costs_read
end WTAP.Frontier.Cost
