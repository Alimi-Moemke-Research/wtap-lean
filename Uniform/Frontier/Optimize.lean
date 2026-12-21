module

public import Uniform.Frontier.OptimizeLP
public import Uniform.Frontier.OptimizeInputPack
public import Uniform.Frontier.BitTime

@[expose] public section

/-!
A single deterministic polynomial-time machine for weighted tree
augmentation. The input contains the graph and costs only. A leading
success bit distinguishes an empty mask from an infeasibility report.
-/
namespace WTAP.Frontier.Optimize
open WTAP.Time Turing.MultiTapeTM ComputableInPolyTime

private def request (z : Raw.Data × (Bool × List ℚ)) := (z.1,z.2.2)

private def success (round : Tape → Tape) :=
  (fun x : Tape => true :: x) ∘ (Cost.weighted round ∘ (pack ∘ request))

def dispatch (round : Tape → Tape) (z : Raw.Data × (Bool × List ℚ)) : Tape :=
  if z.2.1 then success round z
  else [false]

def run (round : Tape → Tape) : Tape → Tape :=
  dispatch round ∘ (fun a => ((Raw.parse a).1,lp a))

private theorem prefix_time : ComputableInPolyTime (fun x : Tape => true :: x) encBits encBits :=
  (bits_encList_polyTime encBool).2.comp ((listAppend encBool).comp
    ((const [true]).prod (bits_encList_polyTime encBool).1))

private theorem dispatch_time {round : Tape → Tape} (ht : ComputableInPolyTime round encBits encBits) :
    ComputableInPolyTime (dispatch round) (encProd Raw.dataEnc lpEnc) encBits := by
  have a := snd Raw.dataEnc lpEnc
  have hp := pack_time.comp ((fst _ _).prod a.snd')
  have hy := (Cost.weighted_time ht).comp hp
  have good := prefix_time.comp hy
  exact a.fst'.ite good (const [false])

theorem run_time {round : Tape → Tape} (ht : ComputableInPolyTime round encBits encBits) :
    ComputableInPolyTime (run round) encBits encBits :=
  (dispatch_time ht).comp (Raw.parse_time.fst'.prod lp_time)

theorem failure_iff (round : Tape → Tape) (I : Instance) :
    run round I.raw = [false] ↔ ¬ ∃ S, Undirected.Augments I.T I.ends S := by
  rw [← lp_false_iff]
  rcases lp_spec I with ⟨r,ha,_⟩ | ⟨ha,_⟩ <;>
    simp [run,Function.comp_apply,dispatch,success,request,ha]

def Approx (I : Instance) (S : Finset (Fin I.l)) : Prop :=
  Undirected.Augments I.T I.ends S ∧
  (∀ z, Cut I.path z →
    (∑ i ∈ S, (I.c i : ℝ)) ≤ 93333/50000 * ∑ i, (I.c i : ℝ) * z i) ∧
  (∀ T, Undirected.Augments I.T I.ends T →
    (∑ i ∈ S, (I.c i : ℝ)) ≤ 93333/50000 * ∑ i ∈ T, (I.c i : ℝ))

def Result (I : Instance) (y : Tape) : Prop :=
  (∃ S, y = true :: mask (outLab I.l) S ∧ Approx I S) ∨
  (y = [false] ∧ Infeasible I)

theorem run_spec {f : Trimming.Context → Tape} (h : History.Complete f (93333/50000))
    (I : Instance) : Result I (run (History.distribution f) I.raw) := by
  rcases lp_spec I with ⟨r,ha,hr,hmin⟩ | ⟨ha,hno⟩
  · obtain ⟨S,hy,hS,hcost⟩ := h.solution (I.attach r hr) I.c I.nonneg
    have bound (z) (hz : Cut I.path z) :
        (∑ i ∈ S, (I.c i : ℝ)) ≤ 93333/50000 * ∑ i, (I.c i : ℝ) * z i :=
      hcost.trans (mul_le_mul_of_nonneg_left (hmin z hz) (by norm_num))
    refine Or.inl ⟨S,?_,hS,bound,fun T hT => ?_⟩
    · simp only [run,Function.comp_apply,dispatch,success,request,ha,parse_eq,ite_true,
        pack_spec I r hr]
      exact congrArg (List.cons true) hy
    · rw [← indicator_cost I T]
      exact bound _ (indicator_cut I hT)
  · exact Or.inr ⟨by simp [run,Function.comp_apply,dispatch,ha],hno⟩

/-- The machine, its time and space bounds and its feasibility decision
are all independent of the numerical test for the approximation ratio. -/
theorem bit_time :
    ∃ algorithm : Tape → Tape, TidyPolyTime algorithm ∧
      (∀ I : Instance, algorithm I.raw = [false] ↔ ¬ ∃ S, Undirected.Augments I.T I.ends S) ∧
      (Cert.IntCheck.accepted = true → ∀ I : Instance, Result I (algorithm I.raw)) := by
  obtain ⟨f,ht,hs⟩ := Main.implementation
  exact ⟨run (History.distribution f),tidy (run_time ht),failure_iff _,fun h => run_spec (hs h)⟩

#print axioms run_time
#print axioms failure_iff
#print axioms run_spec
#print axioms bit_time
end WTAP.Frontier.Optimize
