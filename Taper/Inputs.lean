module

public import Taper.Spec
public import Taper.Price
public import Taper.Rate

@[expose] public section

/-!
# Checks on packed potentials and envelope rows

The header already checks that each potential decreases. Its adjacent
drops can therefore be compared by natural subtraction. The second
envelope is supplied in packed form and checked against the reflected
complement used by the header.
-/
namespace WTAP.Taper

open BinaryEnvelope BinaryEnvelope.Packed

def curveCheck (d : Params) (y : Nat) : Bool :=
  Nat.ble 1 (knot y d.N) &&
  allRows (fun i =>
    let j := Nat.add i 1
    let a := knot y j
    Nat.ble (Nat.sub a (knot y (Nat.add j 1))) (Nat.sub (knot y i) a)) (Nat.sub d.N 1) &&
  rateCheck d.N d.C d.μ y

theorem row_ok {d : Params} {ys : Potentials d} (hd : Base d) (hb : boundaries d ys)
    (i : Fin d.Q) (h : curveCheck d (ys i) = true) :
    Row d (ys i) ∧ rateCheck d.N d.C d.μ (ys i) = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hy,_⟩ := hb
  obtain ⟨hz,_,hm⟩ := hy i
  simp only [curveCheck,Bool.and_eq_true] at h
  obtain ⟨⟨hp,hcv⟩,hr⟩ := h
  have ha : AntitoneOn (curve d (ys i)) (Set.Icc (0:ℝ) 1) := by
    apply interp_anti hd.hn
    intro j hj
    have hh := leRows_sound hm j hj
    rw [show 40 = 40*1 by rfl,lane_shift,Nat.add_comm] at hh
    rw [entry_knot _ _ hj,entry_knot _ _ hj.le]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) (Nat.cast_nonneg _)
  refine ⟨⟨ha,?_,?_,Nat.le_of_ble_eq_true hp⟩,hr⟩
  · intro j hj
    have hh : knot (ys i) (j+1) - knot (ys i) (j+1+1) ≤
        knot (ys i) j - knot (ys i) (j+1) :=
      Nat.le_of_ble_eq_true (allRows_sound hcv j (show j < d.N-1 by omega))
    unfold curve at ha
    rw [rate_knot hd.hn hd.hc ha hj,rate_knot hd.hn hd.hc ha (by omega)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hh)) (Nat.cast_nonneg _)
  · have hh := grid_knot hd.hn d.C (ys i) (Nat.zero_le d.N)
    rw [Nat.cast_zero,zero_div,knot,hz,div_self (Nat.cast_pos.mpr hd.hc : (0:ℝ)<d.C).ne'] at hh
    exact hh

def mirror (d : Params) (w u : Nat) : Bool :=
  allRows (fun j => Nat.beq d.g (Nat.add (lane w j) (lane u (Nat.sub d.W j)))) (Nat.add d.W 1)

theorem mirror_eq {d : Params} {w u : Nat} (h : mirror d w u = true) :
    opposite d w = decode u (d.W+1) := by
  unfold opposite decode
  congr 1
  funext j
  have hh : d.g = lane w (d.W-j.val) + lane u (d.W-(d.W-j.val)) :=
    Nat.beq_eq.mp (allRows_sound h (d.W-j.val) (show d.W-j.val < d.W+1 by omega))
  rw [show d.W-(d.W-j.val) = j.val by omega] at hh
  omega

def Vals (d : Params) (ys : Potentials d) (w : Nat) : Prop :=
  knot w 0 = 0 ∧ midCheck d.W d.C w = true ∧
  ∀ i : Fin d.Q, d.cuts[i.val]?.getD 0 = 0 → zeroCheck d.N d.W d.C (ys i) w = true

instance (d : Params) (ys : Potentials d) (w : Nat) : Decidable (Vals d ys w) := by
  unfold Vals
  infer_instance

end WTAP.Taper

#print axioms WTAP.Taper.row_ok
#print axioms WTAP.Taper.mirror_eq
