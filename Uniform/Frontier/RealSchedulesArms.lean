module

public import Uniform.Frontier.RealSchedulesCore
public import Uniform.Frontier.RealSchedulesRows

@[expose] public section

/-!
Extract compatible profiles for both arms from a table of admissible
branch rows. These arguments come from WTAP.Schedules.
-/
open Finset
noncomputable section
namespace WTAP.Price
open Branch
variable {n : ℕ} {E L : Type*} [Fintype E] {D : Tree (Fin n) E} (A : Arms D L)

theorem arm_first (l : L) (j : Bool) {e : E} (h : A.w l j e ≠ 0) :
    ∃ i, D.src i = A.birth l ∧ A.w l j i ≠ 0 := by
  classical
  suffices ∀ v, ∀ b, D.src b = v → A.w l j b ≠ 0 →
      ∃ i, D.src i = A.birth l ∧ A.w l j i ≠ 0 from this _ e rfl h
  intro v
  refine wellFounded_lt.induction (C := fun u => ∀ b, D.src b = u → A.w l j b ≠ 0 →
      ∃ i, D.src i = A.birth l ∧ A.w l j i ≠ 0) v ?_
  intro u ih b hb hn
  by_cases hv : A.birth l = u
  · exact ⟨b,hb.trans hv.symm,hn⟩
  have how : 0 < flow D.src (A.w l j) u := by
    have hsum := single_le_sum (f := fun a => if D.src a = u then A.w l j a else 0)
      (fun a _ => by split; exact A.w_nonneg _ _ _; exact le_rfl) (mem_univ b)
    simp only [hb,ite_true] at hsum
    exact ((A.w_nonneg _ _ _).lt_of_ne (Ne.symm hn)).trans_le hsum
  have hin : 0 < flow D.dst (A.w l j) u := by
    have hf := A.path l j u
    rw [ite_eq_right hv] at hf
    split at hf <;> linarith
  have hx : ∃ f, D.dst f = u := by
    by_contra! h
    simp [flow,h] at hin
  obtain ⟨f,hf⟩ := hx
  rw [entering _ _ hf] at hin
  exact ih _ ((D.down f).trans_eq hf) f rfl hin.ne'

theorem arm_last {t : E → ℕ → Row} {c : E → Counts n} (rt : Rows D c t)
    (l : L) (j : Bool) {e : E} (h : A.w l j e ≠ 0) :
    ∃ i, D.dst i = A.tip l j ∧ t i (A.birth l).val = t e (A.birth l).val := by
  classical
  suffices ∀ v, ∀ b, D.dst b = v → A.w l j b ≠ 0 →
      ∃ i, D.dst i = A.tip l j ∧ t i (A.birth l).val = t b (A.birth l).val from this _ e rfl h
  intro v
  refine wellFounded_gt.induction (C := fun u => ∀ b, D.dst b = u → A.w l j b ≠ 0 →
      ∃ i, D.dst i = A.tip l j ∧ t i (A.birth l).val = t b (A.birth l).val) v ?_
  intro u ih b hb hn
  subst u
  by_cases hv : A.tip l j = D.dst b
  · exact ⟨b,hv.symm,rfl⟩
  have hu := ((arm_reachable (A.path _ _) (A.w_nonneg _ _) hn).le.trans_lt (D.down b)).ne'
  have how : 0 < flow D.src (A.w l j) (D.dst b) := by
    have hf := A.path l j (D.dst b)
    rw [ite_eq_right hv, ite_eq_right hu.symm, entering _ _ rfl] at hf
    have hp := (A.w_nonneg _ _ _).lt_of_ne (Ne.symm hn)
    linarith
  have hx : ∃ f, D.src f = D.dst b ∧ A.w l j f ≠ 0 := by
    by_contra! h
    have hz : flow D.src (A.w l j) (D.dst b) = 0 := by
      apply sum_eq_zero
      intro f _
      split
      · exact h f ‹_›
      · exact rfl
    exact how.ne' hz
  obtain ⟨f,hf,hp⟩ := hx
  obtain ⟨i,hi,he⟩ := ih _ (hf.symm.trans_lt (D.down f)) f rfl hp
  exact ⟨i,hi,he.trans (rt.branch (A.birth l) b f hf hu)⟩

theorem arm_constant {t : E → ℕ → Row} {c : E → Counts n} (rt : Rows D c t)
    (l : L) (j : Bool) {e f : E} (he : A.w l j e ≠ 0) (hf : A.w l j f ≠ 0) :
    t e (A.birth l).val = t f (A.birth l).val := by
  obtain ⟨i,hi,hi'⟩ := arm_last A rt l j he
  obtain ⟨k,hk,hk'⟩ := arm_last A rt l j hf
  rw [← hi', ← hk', D.single (hi.trans hk.symm)]


/-- Compatible rows determine one profile for both sides of each portion.
The existence of a second endpoint is optional. A vacant arm receives
the reflected profile of its partner. -/
theorem arm_rows {t : E → ℕ → Row} {c : E → Counts n} (rt : Rows D c t)
    (ht : Compatible D t) :
    ∃ U : L → Bool → Row, (∀ l, opposite (U l false) = U l true) ∧
      ∀ l j e, A.w l j e ≠ 0 → ∃ b, variant (t e (A.birth l).val) b = U l j := by
  classical
  have pick (l : L) : ∃ U : Bool → Row, opposite (U false) = U true ∧
      ∀ j e, A.w l j e ≠ 0 → ∃ b, variant (t e (A.birth l).val) b = U j := by
    let r := fun e => t e (A.birth l).val
    by_cases h : ∃ e, A.w l false e ≠ 0
    · obtain ⟨e,he⟩ := h
      by_cases h' : ∃ f, A.w l true f ≠ 0
      · obtain ⟨f,hf⟩ := h'
        obtain ⟨i,hi,hi'⟩ := arm_first A l false he
        obtain ⟨k,hk,hk'⟩ := arm_first A l true hf
        have hne : i ≠ k := by
          intro h
          subst k
          exact (A.separate l i hi).elim hi' hk'
        refine ⟨fun j => if j then variant (r k) (isLight (r i))
          else variant (r i) (isLight (r k)), ht (A.birth l) i k hi hk hne, ?_⟩
        intro j b hb
        cases j
        · exact ⟨isLight (r k), by rw [arm_constant A rt l false hb hi']; rfl⟩
        · exact ⟨isLight (r i), by rw [arm_constant A rt l true hb hk']; rfl⟩
      · refine ⟨fun j => if j then opposite (variant (r e) true)
            else variant (r e) true, rfl, ?_⟩
        intro j b hb
        cases j
        · exact ⟨true, by rw [arm_constant A rt l false hb he]; rfl⟩
        · exact (h' ⟨b,hb⟩).elim
    · by_cases h' : ∃ f, A.w l true f ≠ 0
      · obtain ⟨f,hf⟩ := h'
        refine ⟨fun j => if j then variant (r f) true
          else opposite (variant (r f) true), ?_, ?_⟩
        · change opposite (opposite (variant (r f) true)) = variant (r f) true
          cases variant (r f) true <;> rfl
        intro j b hb
        cases j
        · exact (h ⟨b,hb⟩).elim
        · exact ⟨true, by rw [arm_constant A rt l true hb hf]; rfl⟩
      · refine ⟨fun _ => .base, rfl, ?_⟩
        intro j b hb
        cases j
        · exact (h ⟨b,hb⟩).elim
        · exact (h' ⟨b,hb⟩).elim
  choose U hu hp using pick
  exact ⟨U,hu,hp⟩

#print axioms arm_rows
end WTAP.Price
end
