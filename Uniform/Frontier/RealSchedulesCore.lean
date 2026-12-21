module

public import Uniform.Frontier.RealPricesCore

@[expose] public section


/-!
Alignment and payment on the common schedule clock, from WTAP.Schedules.
Progress is the per-edge invariant of WTAP.Deficit.
-/
open Finset
noncomputable section
namespace WTAP
variable {n : ℕ}

/-- The properties of the schedule and the actual purchases seen by one edge.
The bonus function can be different at each stage. The target function is absent. -/
structure Progress (c : Counts n) (D : ℕ → ℝ) (μ k : ℝ)
    (P : ℕ → ℝ → ℝ) (Φ : ℕ → ℝ → ℝ → ℝ) (B : ℕ → ℝ) : Prop where
  mono : ∀ i < n, D (i+1) ≤ D i
  repair : ∀ i < n, D (i+1) ≤ max (D i - Φ i (c.a i) (D i) - B i) 0
  schedule : ∀ j ≤ n, tailSum n j (fun i => c.request μ P i - B i) ≤ k

end WTAP

namespace WTAP.Price

variable {n : ℕ} {E L : Type*} [Fintype E] [Fintype L]
    {D : Tree (Fin n) E} (A : Arms D L) (x : L → ℝ)

/-- The identities tying the scheduler's data to an edge's counters. -/
structure Aligned (c : E → Counts n) : Prop where
  activation : ∀ e (t : Fin n), (c e).d t.val = mass A x keep e t
  birth : ∀ e (t : Fin n), (c e).a t.val ≤ mass A x full e t

theorem Aligned.unit {A : Arms D L} {x : L → ℝ} {c : E → Counts n}
    (h : Aligned A x c) (e : E) : ∑ v, mass A x keep e v = 1 := by
  simp only [← h.activation, Fin.sum_univ_eq_sum_range, ← prefix_q _ _ le_rfl, (c e).q1]

structure Paid (c : E → Counts n) (μ k : ℝ) (P : E → ℕ → ℝ → ℝ)
    (w : L → Choice → ℝ) : Prop where
  nonneg : ∀ l j, 0 ≤ w l j
  total : ∀ l, ∑ j, w l j = 2 * μ * x l
  tail : ∀ e j, j ≤ n → tailSum n j
    (fun t => (c e).request μ (P e) t - pad (load A.M w e) t) ≤ k

/-- Hence an execution only needs to establish the two local deficit
inequalities. The suffix field is discharged by the same allocation. -/
theorem Paid.progress {A : Arms D L} {x : L → ℝ} {c : E → Counts n}
    {μ k : ℝ} {P : E → ℕ → ℝ → ℝ} {w : L → Choice → ℝ}
    (h : Paid A x c μ k P w) (e : E) (D₀ : ℕ → ℝ) (Φ : ℕ → ℝ → ℝ → ℝ)
    (mono : ∀ i < n, D₀ (i+1) ≤ D₀ i)
    (step : ∀ i < n, D₀ (i+1) ≤
      max (D₀ i - Φ i ((c e).a i) (D₀ i) - pad (load A.M w e) i) 0) :
    Progress (c e) D₀ μ k (P e) Φ (pad (load A.M w e)) :=
  ⟨mono, step, h.tail e⟩

/-- Down a branch, the old mass reaching a single edge never increases. -/
theorem old_along (hx : ∀ l, 0 ≤ x l) (hr : Retained A)
    (v : Fin n) {i e : E} (h : D.src e = D.dst i) (h' : D.dst i ≠ v) :
    oldMass A x e v ≤ oldMass A x i v := by
  have ht := old_flow A x hx hr v (D.dst i) h'
  rw [entering _ _ rfl] at ht
  have hl := single_le_sum (f := fun a => if D.src a = D.dst i then oldMass A x a v else 0)
    (fun a _ => by split; exact old_nonneg A x hx _ _; exact le_rfl) (mem_univ e)
  simp only [h, ite_true] at hl
  exact hl.trans ht

#print axioms Paid.progress
#print axioms old_along

end WTAP.Price
end
