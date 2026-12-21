module

public import Uniform.Frontier.BinaryKnots
public import Uniform.Frontier.BinaryRatio

@[expose] public section


/-!
A finite verification of the activation parameter. For each source cell
we check its right endpoint, all bonus knots and the inverse images of
all envelope knots. The endpoints of the allowed interval are included
because zero and the cap are bonus knots whenever they are in [0,1].
-/
namespace WTAP.BinaryEnvelope

theorem Data.enumerate_knot (d : Data) (b : ℕ) (s : Bool)
    (check : ℕ → ℤ → ℤ → Bool) (hN : 0 < d.N) (hM : 0 < d.M) (hW : 0 < d.W)
    (hC : 0 < d.C) (hμ : 0 < d.μ) (he : d.enumerate b s check = true)
    {i : ℕ} (hi : i < d.N) {q : ℝ} (hq : 0 ≤ q)
    (hql : q ≤ min ((d.cap b s : ℝ)/d.M) (((i+1:ℕ):ℝ)/d.N))
    (hk : TestKnot d.M d.W (entry d.C d.y (i+1)) ((d.μ:ℝ)/d.C)
      (min ((d.cap b s : ℝ)/d.M) (((i+1:ℕ):ℝ)/d.N)) q) :
    ∃ x t : ℤ, 0 < t ∧ 0 ≤ x ∧ x ≤ t ∧ check i x t = true ∧ q = (x:ℝ)/t := by
  have test := List.all_eq_true.mp he i (List.mem_range.mpr hi)
  simp only [enumerateAt, Bool.and_eq_true] at test
  have accept (x t : ℤ) (ht : 0 < t) (hx : q = (x:ℝ)/t)
      (hc : d.checkedAt b s check i x t = true) :
      ∃ x t : ℤ, 0 < t ∧ 0 ≤ x ∧ x ≤ t ∧ check i x t = true ∧ q = (x:ℝ)/t := by
    have hu := (inRange_iff d.M (d.cap b s) d.N i x t hM hN ht).mpr
      (by rw [← hx]; exact ⟨hq,hql⟩)
    obtain ⟨h0,h1⟩ := inRange_unit hi ht hu
    exact ⟨x,t,ht,h0,h1,by simpa only [checkedAt,hu,ite_true] using hc,hx⟩
  have bonus (m : ℕ) (hm : m ≤ d.M) (eq : q = (m:ℝ)/d.M) :
      ∃ x t : ℤ, 0 < t ∧ 0 ≤ x ∧ x ≤ t ∧ check i x t = true ∧ q = (x:ℝ)/t := by
    exact accept m d.M (Int.natCast_pos.mpr hM) (by simpa using eq)
      (List.all_eq_true.mp test.1.2 m (List.mem_range.mpr (Nat.lt_succ_iff.mpr hm)))
  rcases hk with h | h | ⟨m,hm,eq⟩ | ⟨k,hk,eq⟩
  · exact bonus 0 (Nat.zero_le _) (by simpa using h)
  · rcases min_choice ((d.cap b s : ℝ)/d.M) (((i+1:ℕ):ℝ)/d.N) with h'|h'
    · have hq1 : q ≤ 1 := (le_min_iff.mp hql).2.trans
        ((div_le_iff₀ (Nat.cast_pos.mpr hN : (0:ℝ) < d.N)).mpr
          (by rw [one_mul]; exact Nat.cast_le.mpr hi))
      have hc : d.cap b s ≤ d.M := by
        rw [h.trans h', div_le_iff₀ (Nat.cast_pos.mpr hM : (0:ℝ) < d.M), one_mul] at hq1
        exact Nat.cast_le.mp hq1
      exact bonus _ hc (h.trans h')
    · exact accept (i+1 : ℕ) d.N (Int.natCast_pos.mpr hN)
        (by simpa using h.trans h') test.1.1
  · exact bonus m hm eq
  · rw [entry,threshold_ratio hC hW hμ k] at eq
    exact accept _ _ (mul_pos (Int.natCast_pos.mpr hW) hμ) eq
      (List.all_eq_true.mp test.2 k (List.mem_range.mpr (Nat.lt_succ_iff.mpr hk)))

/-- Soundness of the finite activation tests, with the target search
supplied as a separate integer check. -/
theorem Data.enumerate_grid (d : Data) (b : ℕ) (s : Bool) (check : ℕ → ℤ → ℤ → Bool)
    (hN : 0 < d.N) (hM : 0 < d.M) (hW : 0 < d.W) (hC : 0 < d.C) (hμ : 0 < d.μ)
    (hu : ∀ i, i ≤ d.N → entry d.C d.y i ≤ 1)
    (sound : ∀ i j : ℕ, i < j → j ≤ d.N → ∀ x t : ℤ, 0 < t → 0 ≤ x → x ≤ t →
      check i x t = true →
      entry d.C d.y i - entry d.C d.y j ≤
        ((j:ℝ)-(i:ℝ))/d.N * interpolate d.W d.C (d.env b s)
          (max (entry d.C d.y (i+1) - ((d.μ : ℝ)/d.C)*((x:ℝ)/t)) 0) +
        min (((d.μ : ℝ)/d.C) * (((j:ℝ)-(i:ℝ))/d.N)) (interpolate d.M d.C (d.pay b s) ((x:ℝ)/t)))
    (he : d.enumerate b s check = true) : d.grid b s := by
  intro i j hij hj q hq hqi
  have hi := lt_of_lt_of_le hij hj
  have hl : min ((d.cap b s : ℝ)/d.M) (((i+1:ℕ):ℝ)/d.N) ≤ 1 :=
    (min_le_right _ _).trans ((div_le_iff₀ (Nat.cast_pos.mpr hN : (0:ℝ) < d.N)).mpr
      (by rw [one_mul]; exact Nat.cast_le.mpr hi))
  have hm : 0 < (d.μ : ℝ)/d.C := div_pos (Int.cast_pos.mpr hμ) (Nat.cast_pos.mpr hC)
  refine of_knots hM hW hm (hu (i+1) hi) hl (interp_affine hM d.C (d.pay b s))
    (interp_affine hW d.C (d.env b s)) ?_ hq.1 (le_min hq.2 hqi)
  intro z hz hzl hk
  obtain ⟨x,t,ht,hx,hxt,hc,rfl⟩ := d.enumerate_knot b s check hN hM hW hC hμ he hi hz hzl hk
  exact sound i j hij hj x t ht hx hxt hc

#print axioms Data.enumerate_grid
end WTAP.BinaryEnvelope
