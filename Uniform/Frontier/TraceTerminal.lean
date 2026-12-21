module

public import Uniform.Frontier.TraceStep
public import Uniform.Frontier.Events

@[expose] public section

/-!
Close an actual trace of laws using the marginal budget and the suffix
schedule of the computed allocation. Only the law at the final clock
time has to be packed. Its projection supplies the output guarantee.
-/
noncomputable section
namespace WTAP.Frontier.Trace
open WTAP.Time Trimming Price Finset

variable (I : Input) (m : Schedule.Mode (Fin I.e))

def Finish (Φ : Gain I) : Prop :=
  ∀ (e : Fin I.e) (D B : ℕ → ℝ), D 0 ≤ 1 →
    Progress (realCounts I e) D m.μ m.k (m.P e) (Φ e) B → D I.N ≤ 0

variable {I m} {g : ℝ} {Φ : Gain I} {w : Weights I} {U : ℕ → State I}
    (hw : Allocation.Paid I m w) (h₀ : U 0 = Law.empty _)
    (hs : ∀ i < I.N, Step I g Φ w i (U i) (U (i+1)))

include hw hs

theorem progress (e : Fin I.e) :
    Progress (realCounts I e) (fun i => (U i).miss (path I) e) m.μ m.k
      (m.P e) (Φ e) (payment I w e) :=
  Price.Paid.progress hw e _ _ (fun i hi => (hs i hi).2.2.1 e)
    (fun i hi => (hs i hi).2.2.2 e)

theorem final_cover (hf : Finish I m Φ) :
    ∀ s, 0 < (U I.N).p s → cover (path I) s := by
  apply Law.everywhere
  intro e
  exact hf e _ _ ((U 0).miss_le_one (path I) e) (progress hw hs e)

include h₀
theorem final_marginal (p : RealPiece I) :
    (U I.N).marg p ≤ (g + 2 * m.μ) * Trim.size p := by
  have sp : Spend I.N U Trim.size g m.μ := by
    refine ⟨joint I g,repairCost I w,h₀,fun i hi => (hs i hi).2.1,?_,?_⟩
    · intro l
      have hlt : ((Events.pieceArms I).birth l).val < I.N := ((Events.pieceArms I).birth l).isLt
      simp only [joint,Exec.sharedCost,sum_ite_eq,mem_range,hlt,ite_true,le_refl]
    · intro l
      exact (((Events.plan I).cost_sum (cast I w) l).trans (hw.total l)).le
  exact sp.marginal p

theorem solved {d : ℕ} {bits : Tape} (hf : Finish I m Φ)
    (hp : Packed (realOrder I) (U I.N) d bits) :
    SolvedIn I (g + 2 * m.μ) (realOrder I) (parent I) bits :=
  solved_of_terminal I hp (final_cover hw hs hf) (final_marginal hw h₀ hs)

#print axioms solved
end WTAP.Frontier.Trace
end
