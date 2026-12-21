module

public import Uniform.Frontier.RealBranchGrid

@[expose] public section


/-! The sharper bound. For a light edge two different profiles may
occur. They share the bonus and old-mass domain. All stages of all
edges use the same interpolated potential, irrespective of branch type. -/

noncomputable section
namespace WTAP.Strong

def Y (z : ℕ → ℝ) (r : ℝ) : ℝ := Grid.Z z r + μ*r

/-- Two profiles can coincide. -/
structure Side where
  w : Bool → ℕ → ℝ
  p : ℕ → ℝ
  Q : ℝ

def Side.G (s : Side) (a D : ℝ) :=
  min (Cert.gain (s.w false) a D) (Cert.gain (s.w true) a D)
def Side.P (s : Side) := Cert.bonus s.p

structure Tested (z : ℕ → ℝ) (s : Side) : Prop where
  valid : ∀ b, ∀ j < 24, 0 ≤ s.w b j ∧ s.w b j ≤ 2.5
  step : ∀ b, ∀ r q a : ℝ, 0 ≤ q → q ≤ r → q ≤ s.Q → 0 ≤ a → r + a ≤ 1 →
    Grid.Z z r - μ*a - Cert.gain (s.w b) a (Grid.Z z r + μ*(r-q))
      - min (μ*a) (s.P q) ≤ Grid.Z z (r+a)

variable {z : ℕ → ℝ} {s : Side} {l : ℕ → ℕ → ℝ}

theorem finite_to_real (hz : Grid.PotentialTests μ k z l) (K : ℕ)
    (hw : ∀ b, ∀ j < 24, 0 ≤ s.w b j ∧ s.w b j ≤ 2.5)
    (hp : Grid.BonusTests K s.p) (hQ : s.Q ≤ K / (32:ℝ))
    (hk : ∀ b, Cert.KnotTests (s.w b) s.p μ s.Q z l) : Tested z s :=
  ⟨hw,fun b => Grid.step_of_tests (by norm_num [μ]) (by norm_num [μ])
    hz (hw b) hp hQ (hk b)⟩

theorem Tested.mono (h : Tested z s) {a : ℝ} (ha : 0 ≤ a) : Monotone (s.G a) := by
  intro u v huv
  exact min_le_min (Cert.gain_mono _ (fun j hj => (h.valid false j hj).1) ha huv)
    (Cert.gain_mono _ (fun j hj => (h.valid true j hj).1) ha huv)

private theorem sub_min (x y z : ℝ) : x - min y z = max (x-y) (x-z) := by
  rcases le_total y z with h|h
  · rw [min_eq_left h,max_eq_left (by linarith : x-z ≤ x-y)]
  · rw [min_eq_right h,max_eq_right (by linarith : x-y ≤ x-z)]

theorem Tested.res (h : Tested z s) {a : ℝ} (ha : 0 ≤ a) :
    Monotone (fun u => u - s.G a u) := by
  intro u v huv
  have slope (b : Bool) := Cert.gain_lipschitz (s.w b)
    (fun j hj => (h.valid b j hj).1) ha huv
  simp only [Side.G,sub_min]
  exact max_le_max (by linarith only [slope false]) (by linarith only [slope true])

theorem Tested.test (h : Tested z s) (r q a : ℝ)
    (hq : 0 ≤ q) (hqr : q ≤ r) (hQ : q ≤ s.Q)
    (ha : 0 ≤ a) (hra : r + a ≤ 1) :
    Y z r - s.G a (Y z r - μ*q) - min (μ*a) (s.P q) ≤ Y z (r+a) := by
  have step (b : Bool) := h.step b r q a hq hqr hQ ha hra
  unfold Y Side.G
  rw [show Grid.Z z r + μ*r - μ*q = Grid.Z z r + μ*(r-q) by ring,
      sub_le_iff_le_add, sub_min, max_le_iff]
  exact ⟨by linarith only [step false], by linarith only [step true]⟩

#print axioms finite_to_real
#print axioms Tested.mono
#print axioms Tested.res
#print axioms Tested.test
end WTAP.Strong
end
