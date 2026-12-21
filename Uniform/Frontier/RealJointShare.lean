module

public import Uniform.Frontier.RealJoint
public import Uniform.Frontier.SharingInput

@[expose] public section

/-!
The actual priority arrays and weight numerators extracted from a view
meet the hypotheses of the marked purchase theorem.
-/
noncomputable section
namespace WTAP.Frontier.Sharing
open WTAP.Time Trimming

variable (I : Input) (v : Raw.Vertices I) {D : Law (RealPiece I)} {t : Compress.Table}
    (u : Codec.View (realOrder I) D t) (d : ℕ)
    (hp : 0 < d) (hd : Codec.common t.2 ∣ d)
    {q : Count I v → Fin D.support.card → Fin 24 → ℕ}
    (hv : ∀ a, Placement.Valid d (weight I u d) (rank I v u false a) (rank I v u true a)
      (profile I v a) (q a))

theorem shared (hused : Uses D (Trace.allow I v.val))
    (K : (Marks.law24 hp (weight_total I u d hd) hv).ι → Local.Law (Finset (Count I v)))
    (hs : ∀ i, JointBuy.LocalSpec (freshOrder I v)
      ((Marks.law24 hp (weight_total I u d hd) hv).out i).2 (K i)) :
    Trace.Shared I Strong.g (Trace.strongGain I) v.val D
      (JointBuy.buy (fun i => (u.order i).val) (Marks.law24 hp (weight_total I u d hd) hv)
        K (piece I v)) := by
  have hw (i : Fin D.support.card) : Placement.mass d (weight I u d i) = D.p (u.order i).val := by
    rw [Placement.mass,div_eq_iff (Nat.cast_ne_zero.mpr hp.ne'),mul_comm]
    exact (weight_eq I u d hd i).symm
  have init (j : Bool) : JointBuy.Prefix (freshOrder I v) u.order j (rank I v u j) :=
    fun a _ h => initial I v u hused j a h
  exact JointBuy.shared (freshOrder I v) u.order hp (weight_total I u d hd) hv hw
    (init false) (init true) hused K hs

#print axioms shared
end WTAP.Frontier.Sharing
