module

public import Taper.Spec
public import Taper.Test
public import Taper.Price

@[expose] public section

/-! The two checked hints certify all four corners of the interpolation
rectangle. The cross terms need only fit their combined budget. -/
noncomputable section
namespace WTAP.Taper

open BinaryEnvelope

variable {d : Params} {y : ℕ}

private theorem budget (hd : Base d) {x p : ℕ} (h : x ≤ p * (d.N*d.C)) :
    (x:ℝ) / ((d.N:ℝ)*d.C*d.C) ≤ (p:ℝ) / d.C := by
  rw [div_mul_eq_div_div, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hd.hc),
      div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hd.hn) (Nat.cast_pos.mpr hd.hc))]
  exact_mod_cast h

theorem pair_sound {s z v u p q h g : ℕ} (hd : Base d) (hy : Row d y)
    (ht : checkPair d y s z v u p q h g = true) {t : ℝ} (ht' : t ∈ Set.Icc (0:ℝ) 1) :
    Good (curve d y) (mix t (s/d.C) (z/d.C))
      (mix t (v/d.C) (u/d.C)) (mix t (p/d.C) (q/d.C)) := by
  simp only [checkPair,mark,Bool.and_eq_true,Nat.ble_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨hs,hR⟩,hJ⟩,⟨⟨hz,gR⟩,gJ⟩⟩,hp⟩,hq⟩,hx⟩ := ht
  have corner := @loss_good d.N d.C y
  refine Good.mixSV (corner hd.hn hd.hc hy.convex hy.anti hJ hR)
    (corner hd.hn hd.hc hy.convex hy.anti gJ hR)
    (corner hd.hn hd.hc hy.convex hy.anti hJ gR)
    (corner hd.hn hd.hc hy.convex hy.anti gJ gR)
    (interp_cont hd.hn _ _) (convex hd.hn hy.convex) hy.zero
    ((div_le_one (Nat.cast_pos.mpr hd.hc)).mpr (Nat.cast_le.mpr hs))
    ((div_le_one (Nat.cast_pos.mpr hd.hc)).mpr (Nat.cast_le.mpr hz))
    (by positivity) (by positivity) ht' (budget hd hp) (budget hd hq) ?_
  have hh := budget hd (x := fee d y s u h g + fee d y z v g h) (p := p+q) hx
  rw [Nat.cast_add,Nat.cast_add,add_div,add_div] at hh
  exact hh

theorem cell_sound {d : Params} {e : Edge} {y w j a b h g : Nat}
    (hd : Base d) (hy : Row d y) (ht : checkCell d y w e j a b h g = true) :
    CellOK d y w e j a b := by
  intro t ht'
  exact pair_sound hd hy ht ht'

end WTAP.Taper
end

#print axioms WTAP.Taper.cell_sound
