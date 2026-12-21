module

public import Uniform.Frontier.OptimizeInputRead
public import Uniform.Frontier.OptimizeCost
public import Uniform.Frontier.OptimizeFeasible
public import Uniform.Frontier.CutLPOptimize
public import Uniform.Frontier.Tidy

@[expose] public section


/-!
Exact optimization on a weighted tree instance, without a supplied
feasible vector. This stage is independent of the rounding constant
and the numerical certificate.
-/
namespace WTAP.Frontier.Optimize
open WTAP.Time Turing.MultiTapeTM ComputableInPolyTime

def prepare (d : Raw.Data) : CutLP.CostData :=
  (Raw.incidence d, clear (d.2.2.2.2.map Prod.snd))

def lp : Tape → Bool × List ℚ :=
  CutLP.solve ∘ (prepare ∘ (Prod.fst ∘ Raw.parse))

abbrev lpEnc := encProd encBool (encList encRat)

theorem prepare_time : ComputableInPolyTime prepare Raw.dataEnc CutLP.costDataEnc := by
  have ls := (id' (encIn := Raw.dataEnc)).snd'.snd'.snd'.snd'
  have cs := mapWithInput (f := fun _ p => p.2) ls (snd _ Raw.linkEnc).snd'
  exact Raw.incidence_time.prod (clear_time.comp cs)

theorem lp_time : ComputableInPolyTime lp encBits lpEnc :=
  CutLP.solve_time.comp (prepare_time.comp Raw.parse_time.fst')

theorem prepare_eq (I : Instance) :
    prepare (data I) =
      (List.ofFn (fun e => List.ofFn fun i => decide (e ∈ I.path i)), List.ofFn (prices I)) := by
  rw [prepare,incidence_eq,← clear_spec]
  simp only [data,List.map_ofFn,Function.comp_def]

def Optimal (I : Instance) (r : Fin I.l → ℚ) : Prop :=
  Cut I.path (fun i => (r i : ℝ)) ∧
  ∀ z, Cut I.path z → (∑ i, (I.c i : ℝ) * (r i : ℝ)) ≤ ∑ i, (I.c i : ℝ) * z i

def Infeasible (I : Instance) : Prop :=
  (¬ ∃ S, Undirected.Augments I.T I.ends S) ∧ (¬ ∃ z, Cut I.path z)

theorem lp_spec (I : Instance) :
    (∃ r, lp I.raw = (true,List.ofFn r) ∧ Optimal I r) ∨
    (lp I.raw = (false,[]) ∧ Infeasible I) := by
  simp only [lp,Function.comp_apply,parse_eq,prepare_eq]
  rcases CutLP.solve_spec I.path (prices I) with ⟨r,ha,hr,hmin⟩ | ⟨ha,hno⟩
  · exact Or.inl ⟨r,ha,hr,fun z hz => (prices_le_iff I _ z).mp (hmin z hz)⟩
  · exact Or.inr ⟨ha,mt (feasible_iff_augments I).mpr hno,mt (feasible_iff_cut I).mpr hno⟩

theorem lp_false_iff (I : Instance) :
    lp I.raw = (false,[]) ↔ ¬ ∃ S, Undirected.Augments I.T I.ends S := by
  rcases lp_spec I with ⟨_,ha,hr,_⟩ | ⟨ha,hno⟩
  · have hf := (feasible_iff_augments I).mp ((feasible_iff_cut I).mpr ⟨_,hr⟩)
    simp [ha,hf]
  · exact iff_of_true ha hno.1

def lpBits : Tape → Tape := lpEnc ∘ lp

theorem exact_lp :
    TidyPolyTime lpBits ∧ ∀ I : Instance,
      (∃ r, lpBits I.raw = lpEnc (true,List.ofFn r) ∧ Optimal I r) ∨
      (lpBits I.raw = lpEnc (false,[]) ∧ Infeasible I) := by
  have copy : ComputableInPolyTime (fun z => lpEnc z) lpEnc encBits := of_eq fun _ => rfl
  refine ⟨tidy (copy.comp lp_time),fun I => ?_⟩
  rcases lp_spec I with ⟨r,ha,hr⟩ | ⟨ha,hno⟩
  · exact Or.inl ⟨r,congrArg lpEnc ha,hr⟩
  · exact Or.inr ⟨congrArg lpEnc ha,hno⟩

#print axioms lp_time
#print axioms lp_spec
#print axioms lp_false_iff
#print axioms exact_lp
end WTAP.Frontier.Optimize
