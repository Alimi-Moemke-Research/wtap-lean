module

public import Uniform.Frontier.Optimize

@[expose] public section

/-!
Pass an optimal solution of the ordinary Cut LP and the original costs
to a weighted rounder. The latter can select a supported augmentation
on the expanded tree before projecting it to an original mask. Thus
no enumeration or reweighting of projected outcomes is needed.
-/
namespace WTAP.Frontier.Optimize
open WTAP.Time Turing.MultiTapeTM ComputableInPolyTime

/-- A weighted rounder reads the tree, links, rational cut vector and costs. -/
def Rounds (β : ℝ) (f : Tape → Tape) : Prop :=
  ∀ (I : Input) (c : Fin I.l → ℚ), (∀ i, 0 ≤ c i) →
    Cost.Solution I β c (f (I.raw ++ Selection.Rational.encode c))

def runWeighted (f : Tape → Tape) (a : Tape) : Tape :=
  if (lp a).1 then true :: f (pack ((Raw.parse a).1,(lp a).2)) else [false]

theorem runWeighted_time {f : Tape → Tape} (ht : ComputableInPolyTime f encBits encBits) :
    ComputableInPolyTime (runWeighted f) encBits encBits := by
  have hp := pack_time.comp (Raw.parse_time.fst'.prod lp_time.snd')
  have pre : ComputableInPolyTime (fun x : Tape => true :: x) encBits encBits :=
    (bits_encList_polyTime encBool).2.comp ((listAppend encBool).comp
      ((const [true]).prod (bits_encList_polyTime encBool).1))
  exact lp_time.fst'.ite (pre.comp (ht.comp hp)) (const [false])

theorem runWeighted_failure (f : Tape → Tape) (I : Instance) :
    runWeighted f I.raw = [false] ↔ ¬ ∃ S, Undirected.Augments I.T I.ends S := by
  rw [← lp_false_iff]
  rcases lp_spec I with ⟨r,ha,_⟩ | ⟨ha,_⟩ <;> simp [runWeighted,ha]

def OutputAt (β : ℝ) (I : Instance) (y : Tape) : Prop :=
  (∃ S, y = true :: mask (outLab I.l) S ∧
    Undirected.Augments I.T I.ends S ∧
    (∀ z, Cut I.path z →
      (∑ i ∈ S, (I.c i : ℝ)) ≤ β * ∑ i, (I.c i : ℝ) * z i) ∧
    (∀ T, Undirected.Augments I.T I.ends T →
      (∑ i ∈ S, (I.c i : ℝ)) ≤ β * ∑ i ∈ T, (I.c i : ℝ))) ∨
  (y = [false] ∧ Infeasible I)

theorem runWeighted_spec {β : ℝ} (hb : 0 ≤ β) {f : Tape → Tape}
    (h : Rounds β f) (I : Instance) : OutputAt β I (runWeighted f I.raw) := by
  rcases lp_spec I with ⟨r,ha,hr,hmin⟩ | ⟨ha,hno⟩
  · obtain ⟨S,hy,hS,hcost⟩ := h (I.attach r hr) I.c I.nonneg
    have bound (z) (hz : Cut I.path z) :
        (∑ i ∈ S, (I.c i : ℝ)) ≤ β * ∑ i, (I.c i : ℝ) * z i :=
      hcost.trans (mul_le_mul_of_nonneg_left (hmin z hz) hb)
    refine Or.inl ⟨S,?_,hS,bound,fun T hT => ?_⟩
    · simp only [runWeighted,ha,parse_eq,ite_true,pack_spec I r hr]
      exact congrArg (List.cons true) hy
    · rw [← indicator_cost I T]
      exact bound _ (indicator_cut I hT)
  · exact Or.inr ⟨by simp [runWeighted,ha],hno⟩

/-- One fixed machine, with a uniform time and space polynomial, handles
both infeasible and feasible weighted instances. -/
theorem of_weighted_rounder {β : ℝ} (hb : 0 ≤ β) {f : Tape → Tape}
    (ht : ComputableInPolyTime f encBits encBits) (h : Rounds β f) :
    ∃ algorithm : Tape → Tape, TidyPolyTime algorithm ∧
      ∀ I : Instance, (algorithm I.raw = [false] ↔ ¬ ∃ S, Undirected.Augments I.T I.ends S) ∧
        OutputAt β I (algorithm I.raw) :=
  ⟨runWeighted f,tidy (runWeighted_time ht),fun I =>
    ⟨runWeighted_failure f I,runWeighted_spec hb h I⟩⟩

#print axioms of_weighted_rounder

end WTAP.Frontier.Optimize
