module

public import Uniform.Frontier.BinaryMesh

@[expose] public section


/-! # Superadditivity and complementary budgets on arbitrary uniform meshes

The triangle argument in RealBranchGrid is adapted to rows whose common
mesh size is provided in the numerical certificate. -/
namespace WTAP.BinaryEnvelope
noncomputable section

variable {n C K : ℕ} {v : Array ℤ}

private theorem split_mesh {x : ℝ} (n : ℕ) (hx : 0 ≤ x) :
    ∃ (i : ℕ) (u : ℝ), 0 ≤ u ∧ u ≤ 1 ∧ x*n = (i:ℝ) + u := by
  let i := ⌊x*n⌋₊
  have hi : (i : ℝ) ≤ x*n := Nat.floor_le (mul_nonneg hx (Nat.cast_nonneg _))
  have hi' : x*n < (i:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨i, x*n-i, sub_nonneg.mpr hi, by linarith only [hi'], by ring⟩

private theorem extended {x u : ℝ} {i : ℕ} (hn : 0 < n) (C : ℕ) (v : Array ℤ)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (ex : x*n = (i:ℝ) + u) (hmax : x*n ≤ (n:ℝ)) :
    interpolate n C v x = (1-u) * entry C v i + u * entry C v (i+1) := by
  have hi : i ≤ n := Nat.cast_le (α := ℝ) |>.mp (by linarith only [hu, ex, hmax])
  rcases hi.eq_or_lt with he | hlt
  · have hu0 : u = 0 := by rw [he] at ex; linarith only [ex, hmax, hu]
    have hx : x = (i:ℝ)/n :=
      (eq_div_iff (Nat.cast_pos.mpr hn : (0:ℝ) < n).ne').mpr (by rw [ex,hu0,add_zero])
    rw [hx,interp_grid hn _ _ hi,hu0]
    ring
  · exact interp_cell hn C v hlt hu hu' ex

theorem interp_bonus (hn : 0 < n) (hk : K ≤ n)
    (hz : entry C v 0 = 0) (hnn : ∀ i, i ≤ K → 0 ≤ entry C v i)
    (hs : ∀ i j, i+j ≤ K → entry C v i + entry C v j ≤ entry C v (i+j)) :
    Price.Bonus (interpolate n C v) ((K:ℝ)/n) := by
  let p := entry C v
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hk' : (K:ℝ) ≤ n := Nat.cast_le.mpr hk
  refine ⟨(Grid.interpolant_zero hn _).trans hz, ?_, ?_⟩
  · intro x hx hmax
    obtain ⟨i,u,hu,hu',ex⟩ := split_mesh n hx
    have hupp := (le_div_iff₀ hn').mp hmax
    have hi : i ≤ K := Nat.cast_le (α := ℝ) |>.mp (by linarith only [hu, ex, hupp])
    rcases hi.eq_or_lt with he | hlt
    · have eq : x = (i:ℝ)/n := by
        rw [← he] at hupp
        exact (eq_div_iff hn'.ne').mpr (by linarith only [hu, ex, hupp])
      rw [eq, interp_grid hn _ _ (hi.trans hk)]
      exact hnn i hi
    · rw [interp_cell hn C v (hlt.trans_le hk) hu hu' ex]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu') (hnn i hi))
        (mul_nonneg hu (hnn (i+1) hlt))
  intro x y hx hy hmax
  obtain ⟨i,u,hu,hu',ex⟩ := split_mesh n hx
  obtain ⟨j,w,hw,hw',ey⟩ := split_mesh n hy
  have hxy := (le_div_iff₀ hn').mp hmax
  have hxy' := hxy.trans hk'
  have hupp : (↑(i+j) : ℝ) + (u+w) ≤ K := by
    rw [Nat.cast_add]
    linarith only [ex, ey, hxy]
  have hij : i+j ≤ K := Nat.cast_le (α := ℝ) |>.mp (by linarith only [hupp, hu, hw])
  rw [extended hn C v hu hu' ex (by linarith only [hxy',mul_nonneg hy hn'.le]),
      extended hn C v hw hw' ey (by linarith only [hxy',mul_nonneg hx hn'.le])]
  rcases hij.eq_or_lt with he | hlt
  · rw [← he] at hupp
    have hu0 : u = 0 := by linarith only [hupp, hu, hw]
    have hw0 : w = 0 := by linarith only [hupp, hu, hw]
    have hsum : x+y = (↑(i+j) : ℝ)/n := by
      apply (eq_div_iff hn'.ne').mpr
      rw [Nat.cast_add]
      linarith only [ex, ey, hu0, hw0]
    rw [hsum,interp_grid hn _ _ (hij.trans hk), hu0, hw0]
    simpa using hs i j hij
  have hi : p (i+1) + p j ≤ p (i+j+1) := by
    rw [show i+j+1 = i+1+j by omega]
    exact hs _ _ (by omega)
  have hj : p i + p (j+1) ≤ p (i+j+1) := hs i (j+1) hlt
  rcases le_or_gt (u+w) 1 with hlow | hhigh
  · have es : (x+y)*n = (↑(i+j) : ℝ) + (u+w) := by
      rw [Nat.cast_add]
      linarith only [ex, ey]
    rw [extended hn C v (add_nonneg hu hw) hlow es hxy']
    unfold p at hi hj
    linarith only [mul_le_mul_of_nonneg_left (hs i j hij) (sub_nonneg.mpr hlow),
      mul_le_mul_of_nonneg_left hi hu, mul_le_mul_of_nonneg_left hj hw]
  · have hupp2 : i+j+2 ≤ K := by
      have hlt' : (↑(i+j+1) : ℝ) < K := by
        rw [Nat.cast_succ]
        linarith only [hupp, hhigh]
      exact Nat.cast_lt.mp hlt'
    have htop : p (i+1) + p (j+1) ≤ p (i+j+1+1) := by
      rw [show i+j+1+1 = i+1+(j+1) by omega]
      exact hs _ _ (by omega)
    have es : (x+y)*n = (↑(i+j+1) : ℝ) + (u+w-1) := by
      rw [Nat.cast_succ, Nat.cast_add]
      linarith only [ex, ey]
    have hc := sub_nonneg.mpr hhigh.le
    rw [extended hn C v hc (by linarith only [hu', hw']) es hxy']
    unfold p at htop hi hj
    linarith only [mul_le_mul_of_nonneg_left htop hc,
      mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hw'),
      mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hu')]

/-- Joint budget for opposite orientations, including either endpoint. -/
theorem interp_coupled {l h : ℕ} {w : Array ℤ} {k x : ℝ}
    (hn : 0 < n) (hh : h ≤ n)
    (check : ∀ i : ℕ, l ≤ i → i ≤ h → entry C v i + entry C w (n-i) ≤ k)
    (hlx : (l:ℝ) ≤ x*n) (hxh : x*n ≤ h) :
    interpolate n C v x + interpolate n C w (1-x) ≤ k := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hx : 0 ≤ x*n := (Nat.cast_nonneg _).trans hlx
  let i := ⌊x*n⌋₊
  have hi : (i:ℝ) ≤ x*n := Nat.floor_le hx
  have hi' : x*n < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hlo : l ≤ i := Nat.le_floor hlx
  have hup : i ≤ h := Nat.cast_le.mp (hi.trans hxh)
  rcases hup.eq_or_lt with he | ht
  · have ex : x*n = (i:ℝ) := le_antisymm (he ▸ hxh) hi
    have ex' : (1-x)*n = (↑(n-i) : ℝ) := by
      rw [Nat.cast_sub (hup.trans hh)]
      linarith only [ex]
    rw [(eq_div_iff hn'.ne').mpr ex', (eq_div_iff hn'.ne').mpr ex,
      interp_grid hn _ _ (hup.trans hh), interp_grid hn _ _ (Nat.sub_le n i)]
    exact check i hlo hup
  let u := x*n-(i:ℝ)
  have hu : 0 ≤ u := sub_nonneg.mpr hi
  have hu' : u ≤ 1 := by unfold u; linarith only [hi']
  have hu₁ := sub_nonneg.mpr hu'
  have lt := ht.trans_le hh
  have ex : x*n = (i:ℝ)+u := by unfold u; ring
  have ex' : (1-x)*n = (↑(n-(i+1)) : ℝ) + (1-u) := by
    rw [Nat.cast_sub lt,Nat.cast_succ]
    linarith only [ex]
  rw [interp_cell hn C v lt hu hu' ex,
    interp_cell hn C w (by omega : n-(i+1) < n) hu₁ (by linarith only [hu]) ex',
    show n-(i+1)+1 = n-i by omega]
  linarith only [mul_le_mul_of_nonneg_left (check i hlo hup) hu₁,
    mul_le_mul_of_nonneg_left (check (i+1) (by omega) ht) hu]

end
end WTAP.BinaryEnvelope
