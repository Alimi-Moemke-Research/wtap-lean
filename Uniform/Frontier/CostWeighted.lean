module

public import Uniform.Frontier.Cost

@[expose] public section

/-!
One machine on the concatenation of the original instance and its
objective fields. The parser separates the instance without requiring a
length delimiter. Rounding sees only that prefix, so its output law is
independent of the objective selected later.
-/
namespace WTAP.Frontier.Cost
open WTAP.Time WTAP.Time.Selection.Rational Turing.MultiTapeTM ComputableInPolyTime

def objective (round : Tape → Tape) (x : Tape) : Tape :=
  let p := Raw.parse x
  let src := x.take (x.length - p.2.length)
  unary p.1.2.2.1 ++ p.2 ++ round src

def weighted (round : Tape → Tape) := select ∘ objective round

theorem objective_time {round : Tape → Tape}
    (ht : ComputableInPolyTime round encBits encBits) :
    ComputableInPolyTime (objective round) encBits encBits := by
  have p := Raw.parse_time
  have toList := (bits_encList_polyTime encBool).1
  have toBits := (bits_encList_polyTime encBool).2
  have cs := toList.comp p.snd'
  have len := length_list encBool
  have n := unary_sub.comp ((len.comp toList).prod (len.comp cs))
  have prefixBits := toBits.comp ((takeUnary encBool).comp (toList.prod n))
  have a := toList.comp (ht.comp prefixBits)
  have prefixCost := (listAppend encBool).comp
    ((Codec.unary_time.comp p.fst'.snd'.snd'.fst').prod cs)
  exact toBits.comp ((listAppend encBool).comp (prefixCost.prod a))

theorem weighted_time {round : Tape → Tape}
    (ht : ComputableInPolyTime round encBits encBits) :
    ComputableInPolyTime (weighted round) encBits encBits :=
  select_time.comp (objective_time ht)

theorem weighted_eq (round : Tape → Tape) (I : Input) (c : Fin I.l → ℚ) :
    weighted round (I.raw ++ encode c) =
      select (unary I.l ++ encode c ++ round I.raw) := by
  simp only [weighted,Function.comp_apply,objective,Raw.parse_raw,Raw.data,List.length_append,Nat.add_sub_cancel,
    List.take_left]

theorem weighted_spec {round : Tape → Tape} {β : ℝ} (I : Input)
    (h : Good I β (round I.raw)) (c : Fin I.l → ℚ) (hc : ∀ i, 0 ≤ c i) :
    Solution I β c (weighted round (I.raw ++ encode c)) := by
  rw [weighted_eq]
  exact select_spec h c hc

theorem weighted_of_rounding (round : Tape → Tape)
    (ht : ComputableInPolyTime round encBits encBits)
    (h : ∀ I : Input, Good I (93333/50000) (round I.raw)) :
    ComputableInPolyTime (weighted round) encBits encBits ∧
    ∀ (I : Input) (c : Fin I.l → ℚ), (∀ i, 0 ≤ c i) →
      solution I c (weighted round (I.raw ++ encode c)) :=
  ⟨weighted_time ht,fun I c hc => weighted_spec I (h I) c hc⟩


open Trimming in
theorem weighted_of_table_solver (solve : Context → Tape)
    (ht : ComputableInPolyTime solve contextEnc encBits)
    (h : ∀ I : Input, SolvedIn I (93333/50000) (order I) (parent I) (solve (context I.raw))) :
    ComputableInPolyTime (weighted (rounded (generate solve))) encBits encBits ∧
    ∀ (I : Input) (c : Fin I.l → ℚ), (∀ i, 0 ≤ c i) →
      solution I c (weighted (rounded (generate solve)) (I.raw ++ encode c)) := by
  obtain ⟨time,correct⟩ := rounding_of_table_solver (93333/50000) solve ht h
  exact weighted_of_rounding _ time correct

#print axioms weighted_of_table_solver
#print axioms weighted_time
#print axioms weighted_of_rounding
end WTAP.Frontier.Cost
