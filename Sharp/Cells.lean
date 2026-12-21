module

public import Sharp.Bernstein
public import Uniform.Frontier.BinaryMesh

@[expose] public section


/-! Locating the interpolating cell on each trace. -/
namespace WTAP.BinaryEnvelope.Sharp
open Grid
noncomputable section

theorem mem_between {lo hi k : ℕ} (a : lo ≤ k) (b : k ≤ hi) : k ∈ between lo hi :=
  List.mem_range'.mpr ⟨k-lo,by omega,by omega⟩

theorem Line.bounds (p : Line) {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1) :
    (↑(min p.a (p.a+p.b)) : ℝ) ≤ p.val x ∧ p.val x ≤ (↑(max p.a (p.a+p.b)) : ℝ) := by
  simp only [Int.cast_min,Int.cast_max,Int.cast_add,Line.val]
  rcases le_total 0 (p.b:ℝ) with h|h
  · exact ⟨min_le_of_left_le (le_add_of_nonneg_right (mul_nonneg h hl)),
      le_max_of_le_right (add_le_add le_rfl (mul_le_of_le_one_right h hu))⟩
  · exact ⟨min_le_of_right_le (add_le_add le_rfl (by simpa using mul_le_mul_of_nonpos_left hu h)),
      le_max_of_le_left (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg h hl))⟩

theorem floor_eq (a D : ℤ) (hd : 0 < D) : ⌊(a:ℝ)/D⌋₊ = (a/D).toNat := by
  have h : ⌊(a:ℝ)/D⌋ = a/D := by
    refine Int.floor_eq_iff.mpr ⟨?_,?_⟩
    · rw [le_div_iff₀ (Int.cast_pos.mpr hd)]
      exact_mod_cast Int.ediv_mul_le a hd.ne'
    · rw [div_lt_iff₀ (Int.cast_pos.mpr hd)]
      exact_mod_cast Int.lt_ediv_add_one_mul_self a hd
  rw [← Int.floor_toNat,h]

theorem cell_found {n C : ℕ} {D : ℤ} {x y : ℝ} {w : Window}
    (hn : 0 < n) (hc : 0 < C) (hd : 0 < D) (p : Line) (v : Array ℤ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hw : Holds w x)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (he : p.val x = y*n*D) :
    ∃ k ∈ cells n D p, Holds (w.band p (k*D) ((k+1:ℕ)*D)) x ∧
      (piece v p D k).val x = D*(C:ℝ)*interpolate n C v y := by
  let k := cell n y
  have hp := p.bounds hx hx'
  rw [he] at hp
  have hd' : (0:ℝ) < D := Int.cast_pos.mpr hd
  have hi : k ∈ cells n D p := by
    unfold cells index
    rw [← floor_eq _ _ hd,← floor_eq _ _ hd]
    exact mem_between (min_le_min (Nat.floor_mono ((div_le_iff₀ hd').mpr hp.1)) le_rfl)
      (min_le_min (Nat.floor_mono ((le_div_iff₀ hd').mpr hp.2)) le_rfl)
  have hlo : (k:ℝ) ≤ y*n := sub_nonneg.mp (weight_nonneg n hy)
  have hhi : y*n ≤ (k:ℝ)+1 := by
    have hu : y*n-(k:ℝ) ≤ 1 := weight_le_one hn hy'
    linarith
  refine ⟨k,hi,hw.band p _ _ ?_ ?_,?_⟩
  · rw [he,Int.cast_mul,Int.cast_natCast]
    exact mul_le_mul_of_nonneg_right hlo hd'.le
  · rw [he,Int.cast_mul,Int.cast_natCast,Nat.cast_succ]
    exact mul_le_mul_of_nonneg_right hhi hd'.le
  · rw [interp_cell hn C v (cell_lt hn y) (weight_nonneg n hy) (weight_le_one hn hy')
      (show y*n = (cell n y:ℝ) + weight n y by simp [weight])]
    simp only [piece,add_val,times_val,he,Int.cast_mul,Int.cast_neg,Int.cast_natCast,
      Int.cast_sub,raw,entry,weight,k]
    have hc' : (0:ℝ) < C := Nat.cast_pos.mpr hc
    field_simp
    ring

theorem source_val (d : Data) {i : ℕ} {r x : ℝ} (hn : 0 < d.N) (hc : 0 < d.C)
    (hi : i < d.N) (hx : 0 ≤ x) (hx' : x ≤ 1) (he : r*d.N = i+x) :
    (source d i).val x = d.C * interpolate d.N d.C d.y r := by
  rw [interp_cell hn d.C d.y hi hx hx' he]
  simp only [source,Line.val,Int.cast_sub,raw,entry]
  have hc' : (0:ℝ) < d.C := Nat.cast_pos.mpr hc
  field_simp
  ring

end
end WTAP.BinaryEnvelope.Sharp
