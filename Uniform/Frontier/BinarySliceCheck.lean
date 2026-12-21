module

public import Uniform.Frontier.BinarySliceEnumerate
public import Uniform.Frontier.BinaryCheck

@[expose] public section


/-! A passing slice test gives every source and target inequality on
the indicated interval, intersected with the branch domain. -/
namespace WTAP.BinaryEnvelope
open BinarySuffix

theorem Data.acceptSlice_header (d : Data) (L U : ℕ) (h : d.acceptSlice L U = true) : d.header = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

theorem Data.acceptSlice_grid (d : Data) (L U : ℕ) (h : d.acceptSlice L U = true) (b : ℕ) (hb : b < d.B)
    (s : Bool) : d.sliceGrid L U b s := by
  have hd := d.acceptSlice_header L U h
  obtain ⟨hn,hw,hm,hc,_,_,_,_,_,_,hy,_⟩ := of_decide_eq_true hd
  obtain ⟨hpos,he⟩ := Bool.and_eq_true_iff.mp h
  have hμ : 0 < d.μ := of_decide_eq_true (Bool.and_eq_true_iff.mp hpos).2
  have hl := Bool.and_eq_true_iff.mp (List.all_eq_true.mp he b (List.mem_range.mpr hb))
  refine d.enumerate_sliceGrid L U b s (d.query (prepare d.y) b s) hn hm hw hc hμ
    (d.upper hd) ?_ (by cases s; exact hl.1; exact hl.2)
  intro i j hij hj x t ht hx hxt hq
  have hs : 0 < d.scale t :=
    mul_pos (Int.natCast_pos.mpr hn) (mul_pos ht (Int.natCast_pos.mpr hc))
  have hj' : j < d.y.size := hy.symm ▸ Nat.lt_succ_iff.mpr hj
  obtain ⟨hp,ha⟩ := Bool.and_eq_true_iff.mp hq
  apply d.point b s i j x t hn hm hw hc hμ (d.upper hd _ (hij.trans_le hj)) ht hx hxt
  · rw [Array.getElem?_eq_getElem hj', Option.getD_some]
    exact strip_sound _ _ _ _ _ hs hp j hij hj'
  · rw [Array.getElem?_eq_getElem hj', Option.getD_some]
    exact atIndex_sound _ _ _ _ hs ha j hij hj'

#print axioms Data.acceptSlice_grid
end WTAP.BinaryEnvelope
