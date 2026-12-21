module

public import Uniform.Frontier.BinaryUndirected
public import Mathlib.Topology.Order.Real
public import Mathlib.Analysis.Convex.Topology

@[expose] public section


/-!
Comparison of the attained LP and integral optima for any binary
rounding factor. Adapted from WTAP/Model and Consequences to the
separate Frontier build, including the zero-value case.
-/
namespace WTAP.BinaryExpansion
open Finset Price Undirected
open scoped Classical
variable {V E L : Type} [Fintype V] [Fintype E] [Fintype L]
    {T : E → Bool → V}

omit [Fintype V] [Fintype E] in
/-- Capping at one preserves every row without an upper bound on the initial load. -/
private theorem cap {path : L → Finset E} {x : L → ℝ} (h : Cut path x) :
    Cut path (fun l => min (x l) 1) := by
  refine ⟨fun l => le_min (h.1 l) zero_le_one, ?_⟩
  intro e
  by_cases hx : ∃ l, e ∈ path l ∧ 1 ≤ x l
  · obtain ⟨l,hl,h1⟩ := hx
    let f := fun i => if e ∈ path i then min (x i) 1 else 0
    have hf : ∀ i ∈ (univ : Finset L), 0 ≤ f i := by
      intro i _
      unfold f
      split
      · exact le_min (h.1 _) zero_le_one
      · exact le_rfl
    exact le_trans (by simp [f,hl,h1] : 1 ≤ f l) (single_le_sum hf (mem_univ l))
  · push Not at hx
    apply (h.2 e).trans
    apply sum_le_sum
    intro i _
    by_cases hmem : e ∈ path i
    · simp [hmem, (hx i hmem).le]
    · simp [hmem]

omit [Fintype V] [Fintype E] in
/-- Capping at one reduces minimization of the ordinary unbounded Cut LP
to minimization on a compact nonempty set. -/
theorem lp_attained {A : L → Finset E} (feas : ∃ x, Cut A x)
    (c : L → ℝ) (hc : ∀ l, 0 ≤ c l) :
    ∃ x, Cut A x ∧ (∀ l, x l ≤ 1) ∧
        ∀ y, Cut A y → ∑ l, c l * x l ≤ ∑ l, c l * y l := by
  classical
  let K := Set.Icc (0 : L → ℝ) 1 ∩ ⋂ e : E, {x : L → ℝ | 1 ≤ load A x e}
  have compact : IsCompact K := by
    refine isCompact_Icc.inter_right (isClosed_iInter fun e => isClosed_le continuous_const ?_)
    unfold load
    refine continuous_finsetSum _ (fun l _ => ?_)
    by_cases h : e ∈ A l
    · simp only [ite_eq_left h]
      exact continuous_apply _
    · simp only [ite_eq_right h]
      exact continuous_const
  have cap_mem (x : L → ℝ) (h : Cut A x) : (fun l => min (x l) 1) ∈ K :=
    ⟨⟨(cap h).1,fun l => min_le_right _ _⟩,Set.mem_iInter.mpr (cap h).2⟩
  obtain ⟨z,hz⟩ := feas
  have cont : Continuous (fun x : L → ℝ => ∑ l, c l * x l) :=
    continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_apply l)
  obtain ⟨x,hx,hmin⟩ := compact.exists_isMinOn ⟨_,cap_mem z hz⟩ cont.continuousOn
  refine ⟨x,⟨hx.1.1, fun e => Set.mem_iInter.mp hx.2 e⟩,hx.1.2,fun y hy => ?_⟩
  exact le_trans (hmin (cap_mem y hy)) (sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_left (min_le_left _ _) (hc l))

/-- The gap bound as a comparison of attained optima for the unrestricted
real LP and finite augmentation problem. This includes LP optimum zero. -/
theorem optima {ρ : ℝ} (hb : BinaryRounding ρ) (hT : IsTree T) (ends : L → Bool → V)
    (feas : ∃ x, Cut (path T ends) x) (c : L → ℝ) (hc : ∀ l, 0 ≤ c l) :
    ∃ (x : L → ℝ) (S : Finset L),
      Cut (path T ends) x ∧ Augments T ends S ∧
      (∀ y, Cut (path T ends) y → ∑ l, c l * x l ≤ ∑ l, c l * y l) ∧
      (∀ U, Augments T ends U → ∑ l ∈ S, c l ≤ ∑ l ∈ U, c l) ∧
      ∑ l ∈ S, c l ≤ ρ * ∑ l, c l * x l := by
  classical
  obtain ⟨x,hx,_,hmin⟩ := lp_attained feas c hc
  obtain ⟨M,hm,hcost⟩ := gap hb hT ends hx c hc
  let F := univ.filter (Augments T ends)
  have mem (U : Finset L) : U ∈ F ↔ Augments T ends U := by simp [F]
  obtain ⟨S,hs,hbest⟩ := F.exists_min_image (fun U => ∑ l ∈ U, c l) ⟨M,(mem M).mpr hm⟩
  exact ⟨x,S,hx,(mem S).mp hs,hmin,fun U hu => hbest U ((mem U).mpr hu),
    (hbest M ((mem M).mpr hm)).trans hcost⟩

end WTAP.BinaryExpansion

#print axioms WTAP.BinaryExpansion.optima
