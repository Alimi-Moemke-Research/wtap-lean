module

public import Uniform.Frontier.OfferCore
public import Uniform.Frontier.ScheduleGrid

@[expose] public section

/-!
Each coordinate is the product of a portion width and the height of
the selected sharing profile, in integer units of the same fixed grid.
-/
noncomputable section
namespace WTAP.Frontier.Offer
open WTAP.Time Trimming

variable (I : Input) (v : Raw.Vertices I)

abbrev MarksAt := Sharing.Count I v → Fin 24

def scale := 100000 * (Raw.trimData I).d

theorem grid_spec : grid (context I.raw,v.val) = scale I := by
  simp only [grid,context,realRows]
  rfl

theorem scale_pos : 0 < scale I := Nat.mul_pos (by decide) (Raw.trimData I).positive

theorem scale_bits : scale I ≤ 2^(scale I).size :=
  (Nat.size_le.mp (le_refl (scale I).size)).le

variable (marks : MarksAt I v) (a : Sharing.Count I v)

def budget := Trim.size (Sharing.piece I v a) * Branch.w (Sharing.profile I v a) (marks a).val

def numerator : ℤ :=
  (((Events.row I (Sharing.piece I v a)).2.1 *
    Branch.rawW (Sharing.profile I v a) (marks a).val : ℕ) : ℤ)

theorem charge_spec :
    charge (context I.raw,v.val) (Sharing.item I (Sharing.piece I v a)) (marks a).val =
      numerator I v marks a := by
  simp only [charge,Sharing.item,Profiles.pair_spec,List.getD_eq_getElem?_getD]
  rfl

theorem costs_spec :
    costs (context I.raw,v.val) (List.ofFn fun a => (marks a).val) =
      List.ofFn (numerator I v marks) := by
  rw [costs,Sharing.fresh_spec]
  apply List.ext_getElem
  · simp
  intro i hi _
  rw [List.getElem_map,List.getElem_zip,List.getElem_ofFn,List.getElem_ofFn,List.getElem_ofFn]
  exact charge_spec I v marks _

theorem numerator_eq :
    (numerator I v marks a : ℝ) = scale I * budget I v marks a := by
  have he : ((Raw.trimData I).d : ℝ) * Trim.size (Sharing.piece I v a) =
      (Events.row I (Sharing.piece I v a)).2.1 := (realRow I _).2.2
  rw [numerator,Int.cast_natCast]
  simp only [Nat.cast_mul,← he,scale,Nat.cast_ofNat,budget,Branch.w]
  ring

theorem on_grid : Algorithm.Grid (scale I) (budget I v marks a) :=
  ⟨numerator I v marks a,(numerator_eq I v marks a).symm⟩

theorem nonneg : 0 ≤ budget I v marks a :=
  mul_nonneg (Trim.size_pos _).le (Branch.height _ _ (marks a).isLt).1

theorem upper : budget I v marks a ≤ Trim.size (Sharing.piece I v a) * 2.5 :=
  mul_le_mul_of_nonneg_left (Branch.height _ _ (marks a).isLt).2 (Trim.size_pos _).le

#print axioms costs_spec
#print axioms numerator_eq
#print axioms on_grid
#print axioms nonneg
end WTAP.Frontier.Offer
end
