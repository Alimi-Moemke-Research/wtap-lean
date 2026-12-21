module

public import Uniform.Frontier.EventsRows

@[expose] public section


/-!
Project the terminal law itself from real portions to original links.
The marginal bound is from WTAP.Collapse and the projection argument
is from WTAP.SmallRun. No resampling of the terminal outcomes is needed.
-/
noncomputable section
namespace WTAP
open Finset
open scoped Classical
variable {L C : Type} [Fintype L] [Fintype C]

theorem Law.project_marg (D : Law C) (f : C → L) (l : L) :
    (D.project f).marg l ≤ ∑ c, if f c = l then D.marg c else 0 := by
  simp only [marg,project,ite_sum_zero]
  rw [sum_comm, sum_comm (s := (univ : Finset C))]
  apply sum_le_sum
  intro s _
  have hn : ∀ c ∈ (univ : Finset C), 0 ≤
      if f c = l then (if c ∈ s then D.p s else 0) else 0 := by
    intro c _
    split_ifs <;> first | exact D.nonneg s | exact le_rfl
  have eq : (∑ t : Finset L, if l ∈ t then (if s.image f = t then D.p s else 0) else 0) =
      if l ∈ s.image f then D.p s else 0 := by
    rw [sum_eq_single (s.image f)]
    · simp
    · intro t _ ht
      simp [Ne.symm ht]
    · simp
  rw [eq]
  split
  next h =>
    obtain ⟨c,hc,he⟩ := mem_image.mp h
    simpa only [hc,he,ite_true] using single_le_sum hn (mem_univ c)
  next => exact sum_nonneg hn

namespace Geometry
variable {n : ℕ} {E : Type} [Fintype E] {D : Price.Tree (Fin n) E}
    (A : Price.Arms D L) {x : L → ℝ}


omit [Fintype E] in
/-- Projection only merges outcomes. -/
theorem project_support {T : Type} [Fintype T] (U : Law T) (f : T → L) :
    (U.project f).support ⊆ U.support.image (fun s => s.image f) := by
  intro t ht
  by_contra hn
  have hp : 0 < (U.project f).p t := (mem_filter.mp ht).2
  apply hp.not_ge
  apply sum_nonpos
  intro s _
  split
  next he =>
    exact le_of_not_gt (fun h => hn (mem_image.mpr
      ⟨s,mem_filter.mpr ⟨mem_univ _,h⟩,he⟩))
  next => exact le_rfl

/-- Turn the *same* terminal law into a law on original links. -/
theorem project_last {k : L → ℕ} {β : ℝ} (h : Cut (path A) x)
    (U : Law (Piece A k x)) (hcov : ∀ s, 0 < U.p s → cover (path (arms A k x)) s)
    (hm : ∀ p, U.marg p ≤ β * Trim.size p) :
    let V := U.project (fun p => p.1)
    (∀ s, 0 < V.p s → cover (path A) s) ∧ (∀ l, V.marg l ≤ β * x l) ∧
    V.support.card ≤ U.support.card := by
  let f := fun p : Piece A k x => p.1
  have hs := project_support U f
  refine ⟨?_,fun l => (U.project_marg f l).trans ?_,(card_le_card hs).trans card_image_le⟩
  · intro s hp e
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (hs (mem_filter.mpr ⟨mem_univ _,hp⟩))
    obtain ⟨p,hp',he⟩ := hcov t (mem_filter.mp ht).2 e
    exact ⟨f p,mem_image_of_mem f hp',he⟩
  · have eq : (∑ p : Piece A k x, if f p = l then Trim.size p else 0) = x l := by
      rw [Fintype.sum_sigma, sum_eq_single l]
      · simpa only [f,ite_true] using Trim.size_total h k l
      · intro j _ hj
        simp [f,hj]
      · simp
    rw [← eq, mul_sum]
    apply sum_le_sum
    intro p _
    by_cases h : f p = l <;> simp [h,hm]

end Geometry

namespace Frontier.Trace
open WTAP.Time Trimming

variable (I : Input)

def parent (p : RealPiece I) := p.1

theorem solved_of_terminal {U : Law (RealPiece I)} {β : ℝ} {d : ℕ} {bits : Tape}
    (hp : Packed (realOrder I) U d bits)
    (hc : ∀ s, 0 < U.p s → cover (Geometry.path (Events.pieceArms I)) s)
    (hm : ∀ p, U.marg p ≤ β * Trim.size p) :
    SolvedIn I β (realOrder I) (parent I) bits := by
  obtain ⟨ha,hb,_⟩ := Geometry.project_last (Raw.realArms I) (Raw.realCut I) U hc hm
  refine ⟨U,d,hp,?_,hb⟩
  intro s hs
  apply (Undirected.cover_iff I.tree I.ends s).mp
  rw [Raw.realPath]
  exact ha s hs

#print axioms solved_of_terminal
end Frontier.Trace
end WTAP
end
