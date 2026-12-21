module

public import Taper.Convex
public import Taper.Point
public import Taper.PriceDef

@[expose] public section

/-! The integer tests for a supporting knot and a source anchor imply a
uniform upper bound on the loss over all later targets. -/
noncomputable section
namespace WTAP.Taper

open BinaryEnvelope BinaryEnvelope.Packed
variable {N C y s v R i j : ℕ}

theorem entry_knot (C y : ℕ) (hi : i ≤ N) :
    entry C (decode y (N+1)) i = (knot y i : ℝ) / C := by
  change ((raw (decode y (N+1)) i : ℤ) : ℝ) / C = _
  rw [raw_decode _ _ _ (by omega),Int.cast_natCast]
  rfl

theorem grid_knot (hn : 0 < N) (C y : ℕ) (hi : i ≤ N) :
    interpolate N C (decode y (N+1)) ((i:ℝ)/N) = (knot y i : ℝ) / C := by
  rw [interp_grid hn _ _ hi,entry_knot _ _ hi]

private theorem grid_mem (hn : 0 < N) (hi : i ≤ N) :
    (i:ℝ)/N ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
   (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hi)⟩

theorem knot_anti (hn : 0 < N) (hc : 0 < C)
    (ha : AntitoneOn (interpolate N C (decode y (N+1))) (Set.Icc (0:ℝ) 1))
    (hij : i ≤ j) (hj : j ≤ N) : knot y j ≤ knot y i := by
  have hh := ha (grid_mem hn (hij.trans hj)) (grid_mem hn hj)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg N))
  rw [grid_knot hn C y hj,grid_knot hn C y (hij.trans hj),
      div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hc)] at hh
  exact Nat.cast_le.mp hh

theorem rate_knot (hn : 0 < N) (hc : 0 < C)
    (ha : AntitoneOn (interpolate N C (decode y (N+1))) (Set.Icc (0:ℝ) 1))
    (hi : i < N) :
    rate N C (decode y (N+1)) i = ((N * (knot y i - knot y (i+1)) : ℕ) : ℝ) / C := by
  rw [rate,entry_knot _ _ hi.le,entry_knot _ _ hi,div_sub_div_same,← mul_div_assoc,
      Nat.cast_mul,Nat.cast_sub (knot_anti hn hc ha (Nat.le_succ i) hi)]

theorem validJ_sound (hn : 0 < N) (hc : 0 < C)
    (hcv : Curved N C (decode y (N+1)))
    (ha : AntitoneOn (interpolate N C (decode y (N+1))) (Set.Icc (0:ℝ) 1))
    (hJ : validJ N y v j = true) :
    j ≤ N ∧ ∀ u ∈ Set.Icc (0:ℝ) 1,
      interpolate N C (decode y (N+1)) ((j:ℝ)/N) - (u - (j:ℝ)/N) * ((v:ℝ)/C) ≤
        interpolate N C (decode y (N+1)) u := by
  simp only [validJ,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq] at hJ
  obtain ⟨⟨hj,hl⟩,hr⟩ := hJ
  refine ⟨hj,?_⟩
  intro u hu
  rw [interp_grid hn _ _ hj]
  refine support hn hcv hj ?_ ?_ hu
  · intro h
    rw [rate_knot hn hc ha (by omega),div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hc)]
    have hl' : v ≤ N * (knot y (j-1) - knot y j) := hl.resolve_left h.ne'
    rw [Nat.sub_add_cancel h]
    exact Nat.cast_le.mpr hl'
  · intro h
    rw [rate_knot hn hc ha h,div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hc)]
    exact Nat.cast_le.mpr (hr.resolve_left h.ne)

private theorem anchor (hn : 0 < N) (hc : 0 < C)
    (hi : i < N) {t : ℕ} (ht : t ≤ C) (he : R = C*i+t)
    (hh : knot y i * (C-t) + knot y (i+1) * t ≤ s*C) :
    (R:ℝ)/(N*C) ∈ Set.Icc (0:ℝ) 1 ∧
    interpolate N C (decode y (N+1)) ((R:ℝ)/(N*C)) ≤ (s:ℝ)/C := by
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have hc' : 0 < (C : ℝ) := Nat.cast_pos.mpr hc
  have hr : R ≤ N*C := calc
    R ≤ C*i+C := by omega
    _ = (i+1)*C := by ring
    _ ≤ N*C := Nat.mul_le_mul_right _ hi
  refine ⟨⟨by positivity, (div_le_one (mul_pos hn' hc')).mpr (by exact_mod_cast hr)⟩,?_⟩
  have hu : (t:ℝ)/C ≤ 1 := (div_le_one hc').mpr (Nat.cast_le.mpr ht)
  have ex : (R:ℝ)/(N*C) * N = (i:ℝ)+(t:ℝ)/C := by
    rw [he,Nat.cast_add,Nat.cast_mul]
    field_simp
  rw [interp_cell hn _ _ hi (by positivity) hu ex,entry_knot _ _ hi.le,entry_knot _ _ hi]
  have hw := (Nat.cast_le (α := ℝ)).mpr hh
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub ht,Nat.cast_mul,Nat.cast_mul] at hw
  field_simp
  linarith only [hw]

theorem validR_sound (hn : 0 < N) (hc : 0 < C)
    (hR : validR N C y s R = true) (hs : knot y N < s) :
    (R:ℝ)/(N*C) ∈ Set.Icc (0:ℝ) 1 ∧
    interpolate N C (decode y (N+1)) ((R:ℝ)/(N*C)) ≤ (s:ℝ)/C := by
  simp only [validR,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq] at hR
  rcases hR with (h|e)|⟨hi,hh⟩
  · exact (hs.not_ge h).elim
  · change R = N*C at e
    have h : (R:ℝ)/(N*C) = (N:ℝ)/N := by
      rw [e,Nat.cast_mul]
      have hN := Nat.cast_pos (α := ℝ) |>.mpr hn
      have hC := Nat.cast_pos (α := ℝ) |>.mpr hc
      field_simp
    rw [h,grid_knot hn C y le_rfl]
    exact ⟨grid_mem hn le_rfl,div_le_div_of_nonneg_right
      (Nat.cast_le.mpr hs.le) (Nat.cast_nonneg _)⟩
  · exact anchor hn hc (i := R/C) hi (Nat.mod_lt R hc).le (Nat.div_add_mod R C).symm hh

private theorem loss_bound (hn : 0 < N) (hc : 0 < C) (h : knot y j < s) :
    (s:ℝ)/C + ((v:ℝ)/C)*((R:ℝ)/(N*C)) ≤
      (knot y j:ℝ)/C + ((v:ℝ)/C)*((j:ℝ)/N) + (loss N C y s v R j : ℝ)/((N:ℝ)*C*C) := by
  have he : Nat.ble s (knot y j) = false := Bool.eq_false_iff.mpr (fun ht => h.not_ge (Nat.le_of_ble_eq_true ht))
  have hh : s*(N*C) + R*v ≤ knot y j*(N*C) + j*C*v + loss N C y s v R j := by
    simp only [loss,he,Bool.cond_false]
    change _ ≤ _ + (s*(N*C) + R*v - (knot y j*(N*C) + j*C*v))
    omega
  have hw := (Nat.cast_le (α := ℝ)).mpr hh
  push_cast at hw
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hC : 0 < (C:ℝ) := Nat.cast_pos.mpr hc
  field_simp
  linarith only [hw]

theorem loss_good (hn : 0 < N) (hc : 0 < C)
    (hcv : Curved N C (decode y (N+1)))
    (ha : AntitoneOn (interpolate N C (decode y (N+1))) (Set.Icc (0:ℝ) 1))
    (hJ : validJ N y v j = true) (hR : validR N C y s R = true) :
    Good (interpolate N C (decode y (N+1))) ((s:ℝ)/C) ((v:ℝ)/C)
      ((loss N C y s v R j:ℝ)/((N:ℝ)*C*C)) := by
  obtain ⟨hj,hsup⟩ := validJ_sound hn hc hcv ha hJ
  refine goodPoint (convex hn hcv) (by positivity) (by positivity)
    (grid_mem hn hj) hsup ?_
  rw [grid_knot hn C y hj]
  rcases le_or_gt s (knot y j) with h|h
  · exact Or.inl (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _))
  · obtain ⟨hr,hs⟩ := validR_sound hn hc hR ((knot_anti hn hc ha hj le_rfl).trans_lt h)
    exact Or.inr ⟨_,hr,hs,loss_bound hn hc h⟩

end WTAP.Taper
end

#print axioms WTAP.Taper.loss_good
