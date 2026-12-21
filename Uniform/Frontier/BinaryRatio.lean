module

public import Uniform.Frontier.BinaryEval

@[expose] public section


/-!
The abscissae where the argument of a binary envelope crosses a knot
are rational. We can test membership in the clipped bonus domain
using integer comparisons alone.
-/
namespace WTAP.BinaryEnvelope

/-- Solve y / C − (μ / C) q = s / W for q. -/
theorem threshold_ratio {C W : ℕ} {y μ : ℤ} (hC : 0 < C) (hW : 0 < W)
    (hμ : 0 < μ) (s : ℕ) :
    (((y : ℝ) / C - (s : ℝ) / W) / ((μ : ℝ) / C)) =
    (((((W : ℤ) * y - (s : ℤ) * C) : ℤ) : ℝ) / ((((W : ℤ) * μ) : ℤ) : ℝ)) := by
  have hc' : 0 < (C : ℝ) := by exact_mod_cast hC
  have hw' : 0 < (W : ℝ) := by exact_mod_cast hW
  have hμ' : 0 < (μ : ℝ) := by exact_mod_cast hμ
  push_cast
  field_simp

theorem inRange_iff (M H N i : ℕ) (x b : ℤ)
    (hM : 0 < M) (hN : 0 < N) (hb : 0 < b) :
    inRange M H N i x b = true ↔
      0 ≤ (x : ℝ) / b ∧ (x : ℝ) / b ≤ min ((H : ℝ) / M) (((i+1 : ℕ) : ℝ) / N) := by
  have hm' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  rw [inRange, decide_eq_true_eq, le_min_iff, le_div_iff₀ hb', zero_mul,
    div_le_div_iff₀ hb' hm', div_le_div_iff₀ hb' hn']
  norm_cast

theorem inRange_unit {M H N i : ℕ} {x b : ℤ}
    (hi : i < N) (hb : 0 < b) (h : inRange M H N i x b = true) :
    0 ≤ x ∧ x ≤ b := by
  rw [inRange, decide_eq_true_eq] at h
  have hn : 0 < (N : ℤ) := by exact_mod_cast (Nat.zero_lt_of_lt hi)
  have hc : ((i+1 : ℕ) : ℤ) ≤ N := by exact_mod_cast hi
  refine ⟨h.1, le_of_mul_le_mul_right ?_ hn⟩
  rw [mul_comm b]
  exact h.2.2.trans (mul_le_mul_of_nonneg_right hc hb.le)

end WTAP.BinaryEnvelope

#print axioms WTAP.BinaryEnvelope.threshold_ratio
#print axioms WTAP.BinaryEnvelope.inRange_iff
#print axioms WTAP.BinaryEnvelope.inRange_unit
