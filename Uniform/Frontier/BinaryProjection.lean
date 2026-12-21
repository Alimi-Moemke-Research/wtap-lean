module

public import Uniform.Frontier.RootSpec
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section


/-!
Projecting after a tree expansion. The auxiliary links each cover
just one new edge. The original links may cover any number of new
edges. No condition on the marginal constant is needed.
-/
noncomputable section
namespace WTAP.BinaryExpansion

open Finset
open scoped Classical

variable {E A L : Type}

/-- Incidence properties of the extended path system. -/
structure Extension (P : L → Finset E) (Q : L ⊕ A → Finset (E ⊕ A)) : Prop where
  old : ∀ l e, Sum.inl e ∈ Q (.inl l) ↔ e ∈ P l
  aux : ∀ a, Q (.inr a) = {.inr a}

def extend (x : L → ℝ) : L ⊕ A → ℝ := Sum.elim x (fun _ => 1)

variable [Fintype L] [Fintype A]
  {P : L → Finset E} {Q : L ⊕ A → Finset (E ⊕ A)} (h : Extension P Q)

/-- A fixed comparison vector and the simultaneous marginal guarantee. -/
def Rounded (ρ : ℝ) (P : L → Finset E) (x : L → ℝ) : Prop :=
  ∃ D : Law L, (∀ s, 0 < D.p s → cover P s) ∧ (∀ l, D.marg l ≤ ρ * x l)

include h in
theorem Extension.load_eq (x : L → ℝ) (e : E) :
    load Q (extend x) (.inl e) = load P x e := by
  rw [load, Fintype.sum_sum_type]
  simp [load, extend, h.old, h.aux]

include h in
theorem Extension.feasible {x : L → ℝ} (hx : Cut P x) : Cut Q (extend x) := by
  have hn : ∀ i : L ⊕ A, 0 ≤ extend x i := by
    rintro (l | a)
    · exact hx.1 l
    · exact zero_le_one
  refine ⟨hn, ?_⟩
  rintro (e | a)
  · rw [h.load_eq]
    exact hx.2 e
  · unfold load
    refine le_trans ?_ (single_le_sum ?_ (mem_univ (Sum.inr a)))
    · simp [h.aux, extend]
    · intro i _
      split <;> first | exact hn i | exact le_rfl

def eraseAux (s : Finset (L ⊕ A)) := univ.filter (fun l => Sum.inl l ∈ s)

include h in
omit [Fintype A] in
theorem Extension.cover {s : Finset (L ⊕ A)} (hs : WTAP.cover Q s) :
    WTAP.cover P (eraseAux s) := by
  intro e
  obtain ⟨l | a, hi, he⟩ := hs (.inl e)
  · exact ⟨l, mem_filter.mpr ⟨mem_univ _,hi⟩, (h.old l e).mp he⟩
  · simp [h.aux] at he

def eraseLaw (D : Law (L ⊕ A)) : Law L where
  p t := ∑ s, if eraseAux s = t then D.p s else 0
  nonneg _ := sum_nonneg fun s _ => by split <;> first | exact D.nonneg s | exact le_rfl
  total := by rw [sum_comm]; simp [D.total]

theorem eraseLaw_marg (D : Law (L ⊕ A)) (l : L) :
    (eraseLaw D).marg l = D.marg (.inl l) := by
  rw [Law.marg, Law.marg]
  rw [← sum_filter]
  simp only [eraseLaw]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => by rw [sum_ite_eq]; simp [eraseAux]

include h in
theorem Extension.project {x : L → ℝ} {ρ : ℝ}
    (hD : Rounded ρ Q (extend x)) : Rounded ρ P x := by
  obtain ⟨D, hc, hm⟩ := hD
  refine ⟨eraseLaw D, ?_, fun l => (eraseLaw_marg D l).le.trans (hm (.inl l))⟩
  intro t ht
  by_contra hn
  apply not_le.mpr ht
  apply sum_nonpos
  intro s _
  split
  · next he =>
    exact le_of_not_gt (fun hs => hn (he ▸ h.cover (hc s hs)))
  · exact le_rfl

end WTAP.BinaryExpansion
end

#print axioms WTAP.BinaryExpansion.Extension.feasible
#print axioms WTAP.BinaryExpansion.Extension.project
