module

public import Uniform.Frontier.BinaryEnvelope

@[expose] public section


/-!
# Interpolation for the two-chain inequality

Only integral grid endpoints are tested. The activation mass q may
extend to the upper endpoint of the source cell. Using that endpoint
also in the argument of W permits interpolation without extra slack.
-/

noncomputable section
namespace WTAP.BinaryEnvelope
open Set

variable {g : ℝ}

/-- The source potential on the left is evaluated at the lower end
of its cell. The envelope on the right uses the upper end. -/
def GridBound (s : Side g) (Y P : ℝ → ℝ) (μ m : ℝ) (N : ℕ) : Prop :=
  ∀ i j : ℕ, i < j → j ≤ N → ∀ q ∈ Icc (0:ℝ) m, q ≤ ((i+1:ℕ):ℝ)/N →
    Y ((i:ℝ)/N) - Y ((j:ℝ)/N) ≤
      ((j:ℝ)-(i:ℝ))/N * s.W (max (Y (((i+1:ℕ):ℝ)/N) - μ*q) 0) +
      min (μ * (((j:ℝ)-(i:ℝ))/N)) (P q)

variable {N : ℕ}

private def AffineCells (F : ℝ → ℝ) (N : ℕ) : Prop :=
  ∀ i : ℕ, i < N → ∀ x u : ℝ, 0 ≤ u → u ≤ 1 → x*N = (i:ℝ)+u →
    F x = (1-u)*F ((i:ℝ)/N) + u*F (((i+1:ℕ):ℝ)/N)

private theorem cell (hN : 0 < N) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ (i : ℕ) (u : ℝ), i < N ∧ 0 ≤ u ∧ u ≤ 1 ∧ x*N = (i:ℝ)+u := by
  rcases hx.2.eq_or_lt with h|h
  · subst x
    refine ⟨N-1,1,by omega,zero_le_one,le_rfl,?_⟩
    rw [one_mul,← Nat.cast_succ, show (N-1).succ = N by omega]
  · have hn : (0:ℝ) < N := by exact_mod_cast hN
    have hnn := mul_nonneg hx.1 hn.le
    refine ⟨⌊x*N⌋₊,x*N-⌊x*N⌋₊,(Nat.floor_lt hnn).mpr ?_,sub_nonneg.mpr (Nat.floor_le hnn),
      ?_,by ring⟩
    · simpa only [one_mul] using mul_lt_mul_of_pos_right h hn
    · linarith only [Nat.lt_floor_add_one (x*N)]

private theorem shift (hN : 0 < N) {Y : ℝ → ℝ} (ha : AffineCells Y N) (w : ℝ) :
    AffineCells (fun x => Y x + x*w) N := by
  intro i hi x u hu hu' he
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hx : x = (i:ℝ)/N + u/N := by
    rw [← add_div,← he,mul_div_cancel_right₀ _ hn]
  dsimp only
  rw [ha i hi x u hu hu' he, Nat.cast_succ, hx,add_div]
  ring

private theorem combine {x y u b : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hx : x ≤ b) (hy : y ≤ b) : (1-u)*x + u*y ≤ b := by
  calc
    _ ≤ (1-u)*b + u*b := add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu'))
      (mul_le_mul_of_nonneg_left hy hu)
    _ = _ := by ring

/-- Interpolate a constant bound on forward differences. Endpoints
in the same cell use their ordered fractions instead of independent
interpolation, so no reversed endpoint pair is needed. -/
private theorem interpolate_difference {F : ℝ → ℝ} {C x y : ℝ} (hN : 0 < N)
    (ha : AffineCells F N) (hc : 0 ≤ C) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1)
    (hgrid : ∀ i j : ℕ, i < j → j ≤ N → x ≤ ((i+1:ℕ):ℝ)/N →
      F ((i:ℝ)/N) - F ((j:ℝ)/N) ≤ C) :
    F x - F y ≤ C := by
  obtain ⟨i,u,hi,hu,hu',ex⟩ := cell hN (show x ∈ Icc (0:ℝ) 1 from ⟨hx,hxy.le.trans hy⟩)
  obtain ⟨j,v,hj,hv,hv',ey⟩ := cell hN (show y ∈ Icc (0:ℝ) 1 from ⟨hx.trans hxy.le,hy⟩)
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hlt := mul_lt_mul_of_pos_right hxy hn
  have hxi : x ≤ ((i+1:ℕ):ℝ)/N := by
    rw [le_div_iff₀ hn,ex,Nat.cast_succ]
    exact add_le_add le_rfl hu'
  have hij : i ≤ j := by
    by_contra! h
    have hji : ((j+1:ℕ):ℝ) ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
    rw [Nat.cast_succ] at hji
    linarith only [ex,ey,hlt,hji,hv',hu]
  rw [ha i hi x u hu hu' ex,ha j hj y v hv hv' ey]
  rcases hij.eq_or_lt with he|hl
  · subst j
    have h0 : 0 ≤ v-u := by linarith only [hlt,ex,ey]
    have h1 : v-u ≤ 1 := by linarith only [hv',hu]
    have hh := mul_le_mul_of_nonneg_left (hgrid i (i+1) (by omega) hi hxi) h0
    linarith only [hh,mul_le_of_le_one_left hc h1]
  · have hrow (k : ℕ) (hik : i ≤ k) (hkj : k ≤ j) :
        F ((k:ℝ)/N) ≤ C + ((1-v)*F ((j:ℝ)/N) + v*F (((j+1:ℕ):ℝ)/N)) := by
      have hxk : x ≤ ((k+1:ℕ):ℝ)/N := hxi.trans
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hik) hn.le)
      have hh : F ((k:ℝ)/N) - F ((j:ℝ)/N) ≤ C := by
        rcases hkj.eq_or_lt with hk|hk
        · rw [hk, sub_self]
          exact hc
        · exact hgrid k j hk hj.le hxk
      have ht := hgrid k (j+1) (by omega) hj hxk
      linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hv'),
        mul_le_mul_of_nonneg_left ht hv]
    exact sub_le_iff_le_add.mpr (combine hu hu' (hrow i le_rfl hl.le)
      (hrow (i+1) (by omega) hl))

/-- The diagonal inequality at one fixed activation mass only needs
the mesh inequalities at that same mass. -/
theorem grid_diagonal_at (s : Side g) (Y P : ℝ → ℝ) {μ m : ℝ} (hN : 0 < N)
    (hμ : 0 ≤ μ) (hP : ∀ q ∈ Icc (0:ℝ) m, 0 ≤ P q)
    (hmono : AntitoneOn Y (Icc (0:ℝ) 1)) (hY : ∀ r ∈ Icc (0:ℝ) 1, Y r ≤ 1)
    (haff : ∀ i : ℕ, i < N → ∀ x u : ℝ, 0 ≤ u → u ≤ 1 → x*N = (i:ℝ)+u →
      Y x = (1-u)*Y ((i:ℝ)/N) + u*Y (((i+1:ℕ):ℝ)/N))
    {r q a : ℝ} (hq : q ∈ Icc (0:ℝ) m) (hr : q ≤ r) (ha : 0 < a) (hend : r+a ≤ 1)
    (hgrid : ∀ i j : ℕ, i < j → j ≤ N → q ≤ ((i+1:ℕ):ℝ)/N →
      Y ((i:ℝ)/N) - Y ((j:ℝ)/N) ≤
        ((j:ℝ)-(i:ℝ))/N * s.W (max (Y (((i+1:ℕ):ℝ)/N) - μ*q) 0) +
        min (μ * (((j:ℝ)-(i:ℝ))/N)) (P q)) :
    drop Y μ (P q) r a ≤ a * s.W (max (Y r - μ*q) 0) := by
  let w := s.W (max (Y r - μ*q) 0)
  have hr0 := hq.1.trans hr
  have hra : r < r+a := lt_add_of_pos_right r ha
  have hri : r ∈ Icc (0:ℝ) 1 := ⟨hr0,hra.le.trans hend⟩
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have harg (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : max (Y x - μ*q) 0 ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_right _ _,max_le ((sub_le_self _ (mul_nonneg hμ hq.1)).trans
      (hY x hx)) zero_le_one⟩
  have grid (i j : ℕ) (hij : i < j) (hj : j ≤ N) (hi : r ≤ ((i+1:ℕ):ℝ)/N) :
      Y ((i:ℝ)/N) - Y ((j:ℝ)/N) ≤ ((j:ℝ)/N-(i:ℝ)/N) * w +
        min (μ * ((j:ℝ)/N-(i:ℝ)/N)) (P q) := by
    have hu : ((i+1:ℕ):ℝ)/N ∈ Icc (0:ℝ) 1 := by
      refine ⟨hr0.trans hi, (div_le_iff₀ hn).mpr ?_⟩
      rw [one_mul]
      exact_mod_cast (Nat.succ_le_of_lt hij).trans hj
    have hw : s.W (max (Y (((i+1:ℕ):ℝ)/N) - μ*q) 0) ≤ w :=
      s.mono (harg _ hu) (harg _ hri)
        (max_le_max (sub_le_sub (hmono hri hu hi) le_rfl) le_rfl)
    rw [div_sub_div_same]
    exact (hgrid i j hij hj (hr.trans hi)).trans (add_le_add
      (mul_le_mul_of_nonneg_left hw
        (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hij.le)) hn.le)) le_rfl)
  have hcap : Y r - Y (r+a) - a*w ≤ P q := by
    have hh := interpolate_difference hN (shift hN haff w) (hP q hq) hr0 hra hend
      (by
        intro i j hij hj hi
        have h := (grid i j hij hj hi).trans (add_le_add le_rfl (min_le_right _ _))
        linarith only [h])
    linarith only [hh]
  have hslope : Y r - Y (r+a) - a*w ≤ μ*a := by
    have hh := interpolate_difference hN (shift hN haff (w+μ)) (le_refl 0) hr0 hra hend
      (by
        intro i j hij hj hi
        have h := (grid i j hij hj hi).trans (add_le_add le_rfl (min_le_left _ _))
        linarith only [h])
    linarith only [hh]
  exact sub_le_comm.mp (le_min hslope hcap)

/-- The conservative endpoint test implies the diagonal inequality
at every real source and target. No interpolation in q is needed. -/
theorem grid_diagonal (s : Side g) (Y P : ℝ → ℝ) {μ m : ℝ} (hN : 0 < N)
    (hμ : 0 ≤ μ) (hP : ∀ q ∈ Icc (0:ℝ) m, 0 ≤ P q)
    (hmono : AntitoneOn Y (Icc (0:ℝ) 1)) (hY : ∀ r ∈ Icc (0:ℝ) 1, Y r ≤ 1)
    (haff : ∀ i : ℕ, i < N → ∀ x u : ℝ, 0 ≤ u → u ≤ 1 → x*N = (i:ℝ)+u →
      Y x = (1-u)*Y ((i:ℝ)/N) + u*Y (((i+1:ℕ):ℝ)/N))
    (hgrid : GridBound s Y P μ m N)
    {r q a : ℝ} (hq : q ∈ Icc (0:ℝ) m) (hr : q ≤ r) (ha : 0 < a) (hend : r+a ≤ 1) :
    drop Y μ (P q) r a ≤ a * s.W (max (Y r - μ*q) 0) :=
  grid_diagonal_at s Y P hN hμ hP hmono hY haff hq hr ha hend
    (fun i j hi hj => hgrid i j hi hj q hq)

end WTAP.BinaryEnvelope
end

#print axioms WTAP.BinaryEnvelope.grid_diagonal
