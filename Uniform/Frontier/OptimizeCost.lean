module

public import Uniform.Frontier.OptimizeInput
public import Uniform.Frontier.EncodeTime

@[expose] public section


/-!
Clear all cost denominators with a single positive multiplier.
Nonnegative input costs make the absolute numerators exact. The same
order on objective values holds for arbitrary real vectors.
-/
namespace WTAP.Frontier.Optimize
open WTAP.Time Finset Turing.MultiTapeTM ComputableInPolyTime

def clear (qs : List ℚ) : List ℕ := qs.map (Codec.numerator (Codec.common qs))

theorem clear_time : ComputableInPolyTime clear (encList encRat) (encList encNat) :=
  mapWithInput (f := fun qs => Codec.numerator (Codec.common qs)) id'
    (Codec.numerator_time (Codec.common_time.comp (fst _ _)) (snd _ _))

def prices (I : Instance) (i : Fin I.l) : ℕ :=
  Codec.numerator (Codec.common (List.ofFn I.c)) (I.c i)

theorem clear_spec (I : Instance) : clear (List.ofFn I.c) = List.ofFn (prices I) := by
  rw [clear,List.map_ofFn]
  rfl

theorem prices_eq (I : Instance) (i : Fin I.l) :
    (prices I i : ℝ) = (Codec.common (List.ofFn I.c) : ℝ) * (I.c i : ℝ) := by
  have hd : (I.c i).den ∣ Codec.common (List.ofFn I.c) :=
    (Codec.common_dvd _ _).mp (dvd_refl _) _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have h := Codec.numerator_eq (I.nonneg i) hd
  simpa only [prices,Rat.cast_mul,Rat.cast_natCast] using congrArg (fun q : ℚ => (q : ℝ)) h.symm

theorem prices_le_iff (I : Instance) (r z : Fin I.l → ℝ) :
    (∑ i, (prices I i : ℝ) * r i) ≤ (∑ i, (prices I i : ℝ) * z i) ↔
    (∑ i, (I.c i : ℝ) * r i) ≤ (∑ i, (I.c i : ℝ) * z i) := by
  simp only [prices_eq,mul_assoc,← mul_sum]
  exact mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (Codec.common_pos _))


#print axioms clear_time
#print axioms clear_spec
#print axioms prices_le_iff
end WTAP.Frontier.Optimize
