module

public import Uniform.Frontier.BinaryReduction
public import Uniform.Frontier.CostObjective

@[expose] public section


/-!
The binary reduction on arbitrary undirected trees. The orientation
argument follows WTAP/Undirected.lean, with the numbering routine
from RootSpec. No common root or labelling order is part of the input.
-/
noncomputable section
namespace WTAP.BinaryExpansion
open Finset Price Undirected
open scoped Classical
variable {V E L : Type} {T : E → Bool → V}

/-- Orient every edge from outside to inside its component away from the root. -/
private theorem orient (hT : IsTree T) (r : V) :
    ∃ (S : E → V → Prop) (j : E → Bool), ∀ e,
      off T e (S e) ∧ ¬ S e r ∧ ¬ S e (T e (j e)) ∧ S e (T e (!(j e))) := by
  choose S hs using fun e => cuts e r hT
  have hh (e : E) : ∃ j : Bool, ¬ S e (T e j) ∧ S e (T e (!j)) := by
    have hn := (hs e).2.1
    unfold same at hn
    by_cases h : S e (T e false)
    · exact ⟨true, fun h' => hn (iff_of_true h h'), h⟩
    · exact ⟨false,h,by_contradiction fun h' => hn (iff_of_false h h')⟩
  choose j hj using hh
  exact ⟨S,j,fun e => ⟨(hs e).1,(hs e).2.2,hj e⟩⟩

/-- Break ties in any finite collection of natural numbers by arbitrary
distinct indices. -/
private theorem order_by [Fintype V] (d : V → ℕ) :
    ∃ π : V ≃ Fin (Fintype.card V), ∀ u v, d u < d v → π u < π v := by
  let idx := Fintype.equivFin V
  let π := (idx.trans (Equiv.ofBijective (Time.Root.code (d ∘ idx.symm))
    (Time.Root.bijective _))).trans (finCongr (Fintype.card_fin _))
  refine ⟨π, fun u v huv => ?_⟩
  apply Time.Root.number_mono (d := d ∘ idx.symm) (u := idx u) (v := idx v)
  exact Or.inl (by simpa using huv)

/-- The set of separating cuts from the root grows by exactly one on descent.
Its cardinality provides the desired order. -/
private theorem order_edges [Fintype V] [Fintype E] (r : V) (S : E → V → Prop) (j : E → Bool)
    (hs : ∀ e, off T e (S e) ∧ ¬ S e r ∧ ¬ S e (T e (j e)) ∧ S e (T e (!(j e)))) :
    ∃ π : V ≃ Fin (Fintype.card V), ∀ e, π (T e (j e)) < π (T e (!(j e))) := by
  let B (v : V) := univ.filter (fun f => S f v)
  obtain ⟨π,hπ⟩ := order_by (fun v => (B v).card)
  refine ⟨π, fun e => hπ _ _ (Finset.card_lt_card ⟨?_,?_⟩)⟩
  · intro f hf
    obtain ⟨huf,hsf⟩ := mem_filter.mp hf
    by_cases h : e = f
    · subst f
      exact ((hs e).2.2.1 hsf).elim
    exact mem_filter.mpr ⟨huf, ((oriented _ _ (j e)).mp ((hs f).1 e h)).mp hsf⟩
  · intro h
    exact (hs e).2.2.1 (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ e,(hs e).2.2.2⟩))).2

variable [Fintype V] [Fintype E]

/-- Root an arbitrary minimally connected input at any prescribed vertex.
The output includes the orientation of each original edge and a bijective
numbering of the vertices with every parent preceding its children. -/
private theorem rooted_full (hT : IsTree T) (r : V) :
    ∃ (π : V ≃ Fin (Fintype.card V)) (D : Tree (Fin (Fintype.card V)) E)
       (j : E → Bool), (∀ e, D.src e = π (T e (j e))) ∧
       (∀ e, D.dst e = π (T e (!(j e)))) ∧ (∀ v, Below D (π r) v) := by
  obtain ⟨S,j,hs⟩ := orient hT r
  obtain ⟨π,hπ⟩ := order_edges r S j hs
  let D : Tree (Fin (Fintype.card V)) E :=
    ⟨fun e => π (T e (j e)), fun e => π (T e (!(j e))), hπ,
      π.injective.comp (single_parent hT r S j hs)⟩
  refine ⟨π,D,j,fun _ => rfl,fun _ => rfl,?_⟩
  have hc : constant (fun v => Below D (π r) (π v)) := by
    apply hT.connected
    intro e
    have hne : D.dst e ≠ π r := by
      intro he
      have hh : T e (!(j e)) = r := π.injective he
      exact (hs e).2.1 (hh ▸ (hs e).2.2.2)
    apply (oriented _ _ (j e)).mpr
    exact ⟨Below.down e, fun h => h.up hne rfl⟩
  intro v
  obtain ⟨u,rfl⟩ := π.surjective v
  exact (hc r u).mp .self

/-- The order and root can be chosen independently of the link set. -/
private theorem order_tree (hT : IsTree T) (ends : L → Bool → V) :
    ∃ (π : V ≃ Fin (Fintype.card V)) (D : Tree (Fin (Fintype.card V)) E)
      (r : Fin (Fintype.card V)), (∀ v, Below D r v) ∧
      path T ends = Rooted.cutPath D (fun l j => π (ends l j)) := by
  obtain ⟨r⟩ := hT.vertex
  obtain ⟨π,D,j,hs,hd,hr⟩ := rooted_full hT r
  exact ⟨π,D,π r,hr,path_eq hT π D j hs hd ends⟩

variable [Fintype L] {ρ : ℝ}

/-- The distribution controls all link marginals simultaneously. -/
theorem distribution (hb : BinaryRounding ρ) (hT : IsTree T) (ends : L → Bool → V)
    {x : L → ℝ} (hx : Cut (path T ends) x) :
    ∃ D : Law L, (∀ s, 0 < D.p s → Augments T ends s) ∧
      (∀ l, D.marg l ≤ ρ * x l) := by
  obtain ⟨π,D,r,hr,hp⟩ := order_tree hT ends
  have hh : Rounded ρ (path T ends) x := by
    rw [hp] at hx ⊢
    exact reduce D hb hr _ _ hx
  obtain ⟨Q,hc,hm⟩ := hh
  exact ⟨Q, fun s hs => (cover_iff hT ends s).mp (hc s hs), hm⟩

/-- One distribution works for all nonnegative real costs. -/
theorem simultaneous (hb : BinaryRounding ρ) (hT : IsTree T) (ends : L → Bool → V)
    {x : L → ℝ} (hx : Cut (path T ends) x) :
    ∃ D : Law L, (∀ s, 0 < D.p s → Augments T ends s) ∧
      ∀ c : L → ℝ, (∀ l, 0 ≤ c l) →
        ∑ s, D.p s * (∑ l ∈ s, c l) ≤ ρ * ∑ l, c l * x l := by
  obtain ⟨D,hc,hm⟩ := distribution hb hT ends hx
  refine ⟨D,hc,fun c h => ?_⟩
  rw [D.cost_identity,mul_sum]
  exact sum_le_sum fun l _ =>
    (mul_le_mul_of_nonneg_left (hm l) (h l)).trans_eq (mul_left_comm _ _ _)

/-- Objective guarantee, also for zero LP value. -/
theorem gap (hb : BinaryRounding ρ) (hT : IsTree T) (ends : L → Bool → V)
    {x : L → ℝ} (hx : Cut (path T ends) x) (c : L → ℝ) (hc : ∀ l, 0 ≤ c l) :
    ∃ S, Augments T ends S ∧ ∑ l ∈ S, c l ≤ ρ * ∑ l, c l * x l := by
  obtain ⟨D,ha,hm⟩ := simultaneous hb hT ends hx
  obtain ⟨S,hS,hle⟩ := D.some_le_mean (fun S => ∑ l ∈ S, c l)
  exact ⟨S,ha S hS,hle.trans (hm c hc)⟩

end WTAP.BinaryExpansion
end

#print axioms WTAP.BinaryExpansion.distribution
#print axioms WTAP.BinaryExpansion.simultaneous
#print axioms WTAP.BinaryExpansion.gap
