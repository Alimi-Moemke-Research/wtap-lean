module
public import Uniform.Frontier.BinarySliced
public import Uniform.Frontier.RealElementary

/-! A concrete certificate using only a quadratic and a three-piece envelope. -/
@[expose] public section
noncomputable section
namespace WTAP.Elementary
open BinaryEnvelope

def side : Side 0.606 := ⟨W,W_mono.monotoneOn _,W_zero,W_one.le⟩

theorem compatible : Compatible side side := by
  intro u _
  change W u + W (1-u) ≤ _
  rw [W,W,max_add,add_max,add_max]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · linarith
  · linarith only [min_le_left (2/3*(1-u)) (0.0455+0.515*(1-u))]
  · linarith only [min_le_left (2/3*u) (0.0455+0.515*u)]
  · linarith only [min_le_right (2/3*(1-u)) (0.0455+0.515*(1-u)),
      min_le_right (2/3*u) (0.0455+0.515*u)]

theorem exampleCertificate : Certificate 0.606 0.646 0.05 Y := by
  refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,Y_zero,Y_one.le,?_⟩
  · exact ((continuous_const.sub (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_id.pow 2))).continuousOn
  · intro r hr
    unfold Y
    nlinarith only [hr.1,mul_le_of_le_one_right hr.1 hr.2]
  · let P := fun q : ℝ => 0.05*q
    have pay (m : ℝ) : Price.Bonus P m :=
      ⟨mul_zero _,fun _ h _ => mul_nonneg (by norm_num) h,
        fun u v _ _ _ => (mul_add _ u v).ge⟩
    have diag (m : ℝ) : Diagonal side P Y 0.646 m := by
      intro q r a hq _ hr ha hh
      have hw := mul_le_mul_of_nonneg_left (W_mono (le_max_left (Y r - 0.646*q) 0)) ha.le
      change Y r - Y (r+a) - min (0.646*a) (0.05*q) ≤ a*W _
      linarith only [hw,step r q a hq hr ha.le hh]
    intro m n _ _ hmn
    exact ⟨side,side,P,P,pay m,pay n,by unfold P; linarith,compatible,diag m,diag n⟩

end WTAP.Elementary
end
