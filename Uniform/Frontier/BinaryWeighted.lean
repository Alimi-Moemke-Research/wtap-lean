module

public import Uniform.Frontier.BinaryUndirected
public import Uniform.Frontier.OptimizeLP

@[expose] public section


/-!
Run the existing exact LP solver on the original weighted instance.
The binary reduction is applied to its optimal vector. Polynomial
time here refers to LP optimization only. The output augmentation
and distribution in the feasible case are existence statements.
-/
namespace WTAP.BinaryExpansion

open Frontier Frontier.Optimize

/-- An optimal rational vector is computed internally. One augmentation
from its rounding distribution works against every feasible real vector
and every integer augmentation of the original instance. -/
theorem weighted {ρ : ℝ} (hρ : 0 ≤ ρ) (hb : BinaryRounding ρ) :
    TidyPolyTime lpBits ∧ ∀ I : Optimize.Instance,
      (∃ r, lpBits I.raw = lpEnc (true,List.ofFn r) ∧ Optimal I r ∧
        ∃ D : Law (Fin I.l), (∀ S, 0 < D.p S → Undirected.Augments I.T I.ends S) ∧
          (∀ i, D.marg i ≤ ρ * (r i : ℝ)) ∧
          ∃ S, 0 < D.p S ∧ Undirected.Augments I.T I.ends S ∧
            (∀ z, Cut I.path z →
              (∑ i ∈ S, (I.c i : ℝ)) ≤ ρ * ∑ i, (I.c i : ℝ) * z i) ∧
            (∀ T, Undirected.Augments I.T I.ends T →
              (∑ i ∈ S, (I.c i : ℝ)) ≤ ρ * ∑ i ∈ T, (I.c i : ℝ))) ∨
      (lpBits I.raw = lpEnc (false,[]) ∧ Infeasible I) := by
  refine ⟨exact_lp.1,fun I => ?_⟩
  rcases exact_lp.2 I with ⟨r,hy,hr⟩ | hin
  · obtain ⟨D,ha,hm⟩ := distribution hb I.tree I.ends hr.1
    obtain ⟨S,hS,hle⟩ := D.some_le_mean (fun S => ∑ i ∈ S, (I.c i : ℝ))
    have bound (z) (hz : Cut I.path z) :
        (∑ i ∈ S, (I.c i : ℝ)) ≤ ρ * ∑ i, (I.c i : ℝ) * z i := by
      refine hle.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hr.2 z hz) hρ))
      rw [D.cost_identity,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        (mul_le_mul_of_nonneg_left (hm i) (by exact_mod_cast I.nonneg i :
          0 ≤ (I.c i : ℝ))).trans_eq (mul_left_comm _ _ _)
    refine Or.inl ⟨r,hy,hr,D,ha,hm,S,hS,ha S hS,bound,fun T hT => ?_⟩
    rw [← indicator_cost I T]
    exact bound _ (indicator_cut I hT)
  · exact Or.inr hin

end WTAP.BinaryExpansion

#print axioms WTAP.BinaryExpansion.weighted
