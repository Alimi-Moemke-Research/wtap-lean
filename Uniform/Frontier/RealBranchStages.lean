module

public import Uniform.Frontier.RealBranchStrong
public import Uniform.Frontier.RealDeficit

@[expose] public section

/-! Deduce the strong marginal bound from the potential, the local gain
tests and the expenditure and progress of an execution. -/
noncomputable section
namespace WTAP.Strong
variable {z : ℕ → ℝ} {l : ℕ → ℕ → ℝ}
variable {n : ℕ}

theorem deficit (c : Counts n) (D B : ℕ → ℝ) (sides : ℕ → Side)
    (hz : Grid.PotentialTests μ k z l) (ht : ∀ i < n, Tested z (sides i))
    (hQ : ∀ i < n, c.q i ≤ (sides i).Q)
    (hd : D 0 ≤ 1) (exec : Progress c D μ k
      (fun i => (sides i).P) (fun i => (sides i).G) B) :
    D n ≤ 0 := by
  apply criterion _ _ _ _ _ _ _ exec hd
    (fun i hi => (ht i hi).mono (c.an i hi))
    (fun i hi => (ht i hi).res (c.an i hi)) (Y z)
  · simp [Y,hz.endpoints.1]
  · simp only [Y,mul_one]
    linarith only [hz.endpoints.2]
  · exact fun i hi => (ht i hi).test _ _ _ (c.qn i hi) (c.qr i hi) (hQ i hi)
      (c.an i hi) (c.cap i hi)

/-- This theorem consumes the numerical tests and a rounding trace.
Feasibility of the terminal sets is a conclusion, never a trace field. -/
theorem of_stages {E L : Type} [Fintype L] {path : L → Finset E}
    {x : L → ℝ} {D : ℕ → Law L} (hz : Grid.PotentialTests μ k z l)
    (spend : Spend n D x g μ)
    (hedge : ∀ e, ∃ (c : Counts n) (B : ℕ → ℝ) (sides : ℕ → Side),
      (∀ i < n, Tested z (sides i)) ∧ (∀ i < n, c.q i ≤ (sides i).Q) ∧
      Progress c (fun i => (D i).miss path e) μ k
        (fun i => (sides i).P) (fun i => (sides i).G) B) :
    Rounding path x (93333/50000) := by
  rw [← factor]
  apply spend.finish
  intro e
  obtain ⟨c,B,S,ht,hQ,he⟩ := hedge e
  exact deficit c _ B S hz ht hQ ((D 0).miss_le_one path e) he

#print axioms deficit
#print axioms of_stages
end WTAP.Strong
end
