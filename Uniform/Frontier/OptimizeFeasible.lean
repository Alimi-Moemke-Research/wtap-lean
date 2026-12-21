module

public import Uniform.Frontier.OptimizeInput
public import Uniform.Frontier.PathSpec

@[expose] public section


/-!
For a tree, an augmentation exists exactly when each edge lies on
some link path. This also characterizes feasibility of the real and
rational cut relaxations. The indicator of an augmentation preserves
its cost, so a bound relative to the relaxation applies to every
augmentation.
-/
namespace WTAP.Frontier.Optimize
open Finset

variable (I : Instance)

theorem feasible_iff_augments :
    (∀ e, ∃ l, e ∈ I.path l) ↔ ∃ S, Undirected.Augments I.T I.ends S := by
  constructor
  · intro h
    refine ⟨univ, (Undirected.cover_iff I.tree I.ends _).mp fun e => ?_⟩
    obtain ⟨l,hl⟩ := h e
    exact ⟨l,mem_univ _,hl⟩
  · rintro ⟨S,hS⟩ e
    obtain ⟨l,_,hl⟩ := (Undirected.cover_iff I.tree I.ends S).mpr hS e
    exact ⟨l,hl⟩

noncomputable def indicator (S : Finset (Fin I.l)) (l : Fin I.l) : ℝ :=
  if l ∈ S then 1 else 0

theorem indicator_cut {S : Finset (Fin I.l)} (h : Undirected.Augments I.T I.ends S) :
    Cut I.path (indicator I S) := by
  have hn (l) : 0 ≤ indicator I S l := by
    unfold indicator
    split <;> first | exact zero_le_one | exact le_rfl
  refine ⟨hn,fun e => ?_⟩
  obtain ⟨l,hs,hl⟩ := (Undirected.cover_iff I.tree I.ends S).mpr h e
  change e ∈ I.path l at hl
  unfold load
  refine le_trans ?_ (single_le_sum ?_ (mem_univ l))
  · simp [hl,indicator,hs]
  · intro i _
    split <;> first | exact hn i | exact le_rfl

theorem indicator_cost (S : Finset (Fin I.l)) :
    (∑ j, (I.c j : ℝ) * indicator I S j) = ∑ j ∈ S, (I.c j : ℝ) := by
  simp only [indicator,mul_ite,mul_one,mul_zero,sum_ite_mem,univ_inter]

theorem feasible_iff_cut :
    (∀ e, ∃ l, e ∈ I.path l) ↔ ∃ z, Cut I.path z := by
  constructor
  · intro h
    obtain ⟨S,hS⟩ := (feasible_iff_augments I).mp h
    exact ⟨_,indicator_cut I hS⟩
  · rintro ⟨z,hz⟩ e
    by_contra hn
    have hm (l) : e ∉ I.path l := fun hl => hn ⟨l,hl⟩
    have he : load I.path z e = 0 := by simp [load,hm]
    exact not_lt_of_ge ((hz.2 e).trans_eq he) zero_lt_one

theorem feasible_iff_rat :
    (∀ e, ∃ l, e ∈ I.path l) ↔ ∃ r : Fin I.l → ℚ, Cut I.path (fun j => (r j : ℝ)) := by
  constructor
  · intro h
    obtain ⟨S,hS⟩ := (feasible_iff_augments I).mp h
    refine ⟨fun j => if j ∈ S then 1 else 0,?_⟩
    simp only [apply_ite,Rat.cast_one,Rat.cast_zero]
    exact indicator_cut I hS
  · rintro ⟨r,hr⟩
    exact (feasible_iff_cut I).mpr ⟨_,hr⟩

#print axioms feasible_iff_augments
#print axioms indicator_cut
#print axioms indicator_cost
#print axioms feasible_iff_cut
#print axioms feasible_iff_rat
end WTAP.Frontier.Optimize
