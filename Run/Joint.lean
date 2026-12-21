module

public import Run.JointQuery
public import Uniform.Frontier.GenericBinaryRational

@[expose] public section

/-! Polynomial bit cost of allocating the fresh purchases.

The machine solver returns a rigid feasible point.  Its common denominator
can grow by a factor bounded in terms of just the dimensions.  This additive
bit increment is independent of the incoming probabilities. -/
namespace WTAP.Frontier.JointLP
open WTAP.Time

private theorem grid {D : ℕ} (h : 0 < D) (q : ℚ)
    (hg : ∃ z : ℤ, (D:ℝ) * (q:ℝ) = z) : q.den ∣ D := by
  obtain ⟨z,hz⟩ := hg
  have he : (D : ℚ)*q = z := by exact_mod_cast hz
  have eq : Rat.divInt z (D : ℤ) = q := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,← he,mul_comm]
    exact mul_div_cancel_right₀ _ (by positivity)
  have hd := Rat.den_dvd z D
  rw [eq] at hd
  exact_mod_cast hd

private theorem factor_bound (m p e : ℕ) :
    (Fintype.card (Row m p e) + 1)^Fintype.card (Row m p e) ≤ 2^(bits m p e) := by
  let r := Fintype.card (Row m p e)
  have hr : r + 1 ≤ 2^r := Nat.succ_le_of_lt Nat.lt_two_pow_self
  refine (Nat.pow_le_pow_left hr r).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold bits
  rw [sq]
  have h : r ≤ m * p + (m * e + (m * e + (p + e))) + 1 := by
    simp only [r,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega
  exact Nat.mul_le_mul h h

theorem solve_spec : Solves solve := by
  classical
  intro m p e d a b c P M hd w β γ ha hb hc hf
  obtain ⟨y,hy⟩ := hf
  obtain ⟨hcols,mcols⟩ := cols_enum m p e
  obtain ⟨hrows,mrows⟩ := rows_enum m p e
  have feasible := feasible_of_good a b c P M ha hb hc hd hy
  obtain ⟨q,hq,hf,hr⟩ := Decision.solve_spec _ _ _ hcols mcols hrows mrows feasible
  refine ⟨fun i l => q (.inl (i,l)),?_,good_of_feasible a b c P M _ ha hb hc hd hf,?_⟩
  · have hm : (pack d a b c P M).2.1.length = m := List.length_ofFn
    have hp : (pack d a b c P M).2.2.1.length = p := List.length_ofFn
    rw [solve,hm,hp,query_eq a b c P M hd,hq,unpack_eq]
  · obtain ⟨k,hk,hbnd,hgrid⟩ := hr.denominator hf.1 d (fun j =>
      ⟨(rhs a b c j : ℤ),by rw [Int.cast_natCast]; exact hf.2 j⟩)
    exact ⟨k,hk,hbnd.trans (factor_bound m p e),fun i l =>
      grid (Nat.mul_pos hd hk) _ (hgrid (.inl (i,l)))⟩

#print axioms solve_time
#print axioms solve_spec
end WTAP.Frontier.JointLP
