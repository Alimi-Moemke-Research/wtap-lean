module

public import Uniform.Frontier.BinaryMesh

@[expose] public section


/-! # Exact integer checks apart from the source-target inequalities -/
namespace WTAP.BinaryEnvelope

theorem Data.upper (d : Data) (hd : d.header = true) :
    ∀ i, i ≤ d.N → entry d.C d.y i ≤ 1 := by
  obtain ⟨_,_,_,hc,_,_,_,_,_,_,_,hy,_,hm,_⟩ := of_decide_eq_true hd
  intro i hi
  have hh : raw d.y i ≤ (d.C:ℤ) := by
    induction i with
    | zero => exact hy.le
    | succ i ih => exact (hm ⟨i,hi⟩).trans (ih (Nat.le_of_succ_le hi))
  exact (div_le_one (Nat.cast_pos.mpr hc : (0:ℝ) < d.C)).mpr (by
    change (raw d.y i : ℝ) ≤ d.C
    exact_mod_cast hh)

theorem Data.lower (d : Data) (hd : d.header = true) : 0 ≤ (d.μ : ℝ) / d.C := by
  obtain ⟨_,_,_,_,_,_,_,_,hm,_⟩ := of_decide_eq_true hd
  exact div_nonneg (by exact_mod_cast hm) (Nat.cast_nonneg _)

end WTAP.BinaryEnvelope
