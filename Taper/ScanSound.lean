module

public import Taper.Scan
public import Taper.TestSound
public import Taper.EdgeSound

@[expose] public section

/-! Any cell meeting the interior of a given edge occurs in the checked
range. The endpoints of that range come from untrusted hints. -/

namespace WTAP.Taper

open BinaryEnvelope.Packed

private theorem ticks (d : Params) : Monotone (tick d) := by
  intro i j hij
  by_cases hi : i = 0
  · subst i
    exact Nat.zero_le _
  · have hj : j ≠ 0 := by omega
    rw [tick,tick,ite_eq_right hi,ite_eq_right hj]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hij _))) _

theorem scan_sound {d : Params} {e : Edge} {y w a : Nat}
    (hd : Base d) (hy : Row d y) (hw : knot w 0 = 0) (h : scan d y w e a = true) :
    EdgeOK d y w e := by
  simp only [scan,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨he,hh⟩,hl⟩,hr⟩,rows⟩ := h
  refine edge_sound hd he hh hw ?_
  intro j _ hj hj'
  have lo : hint a 0 ≤ j := by
    by_contra! h
    exact hj'.not_ge ((ticks d (show j+1 ≤ hint a 0 from h)).trans hl)
  have hi : j < hint a 0 + hint a 1 := by
    by_contra! h
    exact hj.not_ge (hr.trans (ticks d h))
  have ok := allRows_sound rows (j - hint a 0) (by omega)
  rw [Nat.add_sub_of_le lo] at ok
  exact cell_sound hd hy ok

end WTAP.Taper

#print axioms WTAP.Taper.scan_sound
