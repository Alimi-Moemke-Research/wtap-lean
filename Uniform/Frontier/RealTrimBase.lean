module

public import Uniform.Frontier.TrimSpec
public import Mathlib.Tactic.Linarith

@[expose] public section


/-!
Priority prefixes and unit-mass counters for the real trimming algorithm.
These are the WTAP.Prefix lemmas and the WTAP.Deficit counter interface.
-/
noncomputable section
namespace WTAP.Orders

open Finset

variable {Ω P : Type*}

/-- An initial segment of the outcomes ordered by priority rank. -/
def Initial (k : Ω → ℕ) (s : Finset Ω) : Prop :=
  ∀ i ∈ s, ∀ j, k j < k i → j ∈ s

variable [Fintype Ω] [Fintype P]

/-- Length taken from interval i when taking the initial D units in rank order. -/
def front (k : Ω → ℕ) (x : Ω → ℝ) (D : ℝ) (i : Ω) : ℝ :=
  min (x i) (max 0 (D - ∑ j ∈ univ.filter (fun j => k j < k i), x j))

theorem front_nonneg {k : Ω → ℕ} {x : Ω → ℝ} {D : ℝ}
    (hx : ∀ j, 0 ≤ x j) (i : Ω) : 0 ≤ front k x D i :=
  le_min (hx i) (le_max_left _ _)

theorem front_le (k : Ω → ℕ) (x : Ω → ℝ) (D : ℝ) (i : Ω) :
    front k x D i ≤ x i :=
  min_le_left _ _

private theorem front_step {a b d : ℝ} (hb : 0 ≤ b) :
    min b (max 0 (d - a)) + min a d = min (b + a) d := by
  rcases le_total d a with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), min_eq_right hb, min_eq_right h,
      min_eq_right (by linarith : d ≤ b + a), zero_add]
  · rw [max_eq_right (sub_nonneg.mpr h), min_eq_left h]
    rcases le_total b (d - a) with h' | h'
    · rw [min_eq_left h', min_eq_left (by linarith : b + a ≤ d)]
    · rw [min_eq_right h', min_eq_right (by linarith : d ≤ b + a)]
      exact sub_add_cancel _ _

/-- Prefixes of a front segment have the required lengths even in a list
containing zero masses. -/
theorem sum_front {k : Ω → ℕ} (hk : Function.Injective k)
    {x : Ω → ℝ} (hx : ∀ j, 0 ≤ x j) {D : ℝ} (hd : 0 ≤ D)
    (s : Finset Ω) (hs : Initial k s) :
    (∑ j ∈ s, front k x D j) = min (∑ j ∈ s, x j) D := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases eq_empty_or_nonempty s with he | hn
    · simp [he, min_eq_left hd]
    obtain ⟨i, hi, hmax⟩ := s.exists_max_image k hn
    have heq : univ.filter (fun j => k j < k i) = s.erase i := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · intro h
        exact ⟨fun hji => ne_of_lt h (congrArg k hji), hs i hi j h⟩
      · rintro ⟨hne, hj⟩
        exact lt_of_le_of_ne (hmax j hj) (fun h => hne (hk h))
    have hinit : Initial k (s.erase i) := by
      rw [← heq]
      intro j hj l hl
      exact mem_filter.mpr ⟨mem_univ _, lt_trans hl (mem_filter.mp hj).2⟩
    rw [← add_sum_erase s (front k x D) hi, ← add_sum_erase s x hi,
      ih (s.erase i) (erase_ssubset hi) hinit]
    unfold front
    rw [heq]
    exact front_step (hx i)

theorem total_front {k : Ω → ℕ} (hk : Function.Injective k)
    {x : Ω → ℝ} (hx : ∀ j, 0 ≤ x j) {D : ℝ} (hd : 0 ≤ D)
    (hdx : D ≤ ∑ j, x j) :
    (∑ j, front k x D j) = D :=
  (sum_front hk hx hd univ (by intro i _ j _; exact mem_univ j)).trans (min_eq_right hdx)

end WTAP.Orders

namespace WTAP

/-- Prefix counters for a single edge. Birth mass is a, activation mass d. -/
structure Counts (n : ℕ) where
  r : ℕ → ℝ
  q : ℕ → ℝ
  a : ℕ → ℝ
  d : ℕ → ℝ
  r0 : r 0 = 0
  q0 : q 0 = 0
  r1 : r n = 1
  q1 : q n = 1
  birth : ∀ i < n, r (i+1) = r i + a i
  activation : ∀ i < n, q (i+1) = q i + d i
  an : ∀ i < n, 0 ≤ a i
  qn : ∀ i < n, 0 ≤ q i
  qr : ∀ i < n, q i ≤ r i
  cap : ∀ i < n, r i + a i ≤ 1

variable {n : ℕ}

def Counts.request (c : Counts n) (μ : ℝ) (P : ℕ → ℝ → ℝ) (i : ℕ) : ℝ :=
  μ * c.d i + min (μ * c.a i) (P i (c.q i))

end WTAP

#print axioms WTAP.Orders.total_front
