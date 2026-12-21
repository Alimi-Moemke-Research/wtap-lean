module

public import Uniform.Frontier.ActiveProgram
public import Uniform.Frontier.ActiveDirectSpec
public import Uniform.Frontier.SeparatorOffer
public import Uniform.Frontier.PurchaseEval
public import Uniform.Frontier.OfferIntegral

@[expose] public section

/-!
The actual local decomposition algorithm. Instantiate signed separation
and active-face search, then project the cover to its original labels.
The fixed bit bound for CSLib's kernel routine is chosen once for all
inputs. The time bound covers every tape, including malformed offers.
-/
namespace WTAP.Frontier.Active
open WTAP.Time Decomp Turing.MultiTapeTM

theorem solve_spec (C : KernelBound) {p n : ℕ} (P : Fin p → Finset (Fin n))
    (U : Fin n → Fin n → ℤ) {d u b : ℕ} {y : Fin p → ℝ} {z : Fin p → ℤ}
    (hd : 0 < d) (hb : d ≤ 2^b) (hy : ∀ l, 0 ≤ y l)
    (hz : ∀ l, (z l : ℝ) = d * y l) (hi : Local.OddIntegral (Local.augment P))
    (hu : 1 + Fintype.card (Fin p) + Fintype.card (Fin n) ≤ u)
    {s : Decomp.Sep (Fin p ⊕ Fin n) (Fin n)} {run : Oracle}
    (H : Faithful (Local.augment P) (sumLab p n) run
      (Separator.encode (Local.augment P) U finSumFinEquiv.symm (Equiv.refl _)) s) :
    solve C run (Separator.encode (Local.augment P) U finSumFinEquiv.symm (Equiv.refl _),
      d,u,b,List.ofFn z) = Purchase.code (compute C (sumLab p n) P s d u b z) := by
  let x := start P d z
  let r := direct C (sumLab p n) (Local.augment P) s
    (precision u (b+3)) (dim (Fin p ⊕ Fin n)) x
  have he : Fintype.card (Fin n) ≤ Fintype.card (Fin p ⊕ Fin n) := by
    rw [Fintype.card_sum]; omega
  have hu' : dim (Fin p ⊕ Fin n) ≤ u := by unfold dim; rw [Fintype.card_sum]; omega
  have hb' : (x none).toNat ≤ 2^(b+3) := by
    rw [Int.toNat_le]
    simp only [x,start,pow_add,Int.natCast_mul]
    have hh : (d:ℤ) ≤ ↑((2:ℕ)^b) := by exact_mod_cast hb
    norm_num
    push_cast at hh
    omega
  obtain ⟨es,eq,h⟩ := history_spec C H hi he hu' hb' (start_cone hd hy hz hi)
  have heq : r = (es.foldr Result.cons (result0 _),r.2) := Prod.ext eq rfl
  have labels : pack finSumFinEquiv.symm = pack (sumLab p n) := funext sum_pack
  simp only [solve,List.length_ofFn,initial_spec,sum_vec]
  erw [h]
  change finish p (Separator.vec (sumLab p n) x) (es.reverse.map (pack (sumLab p n))) =
    Purchase.code (emit r x)
  rw [heq,← sum_vec,← labels]
  exact finish_spec x es r.2

theorem solves (C : KernelBound) : Purchase.Solves (solve C Separator.run) := by
  intro I v m
  obtain ⟨s,H⟩ := offer_faithful I v
  refine ⟨C,_,?_,Offer.choice_spec I v m C (sumLab (Sharing.freshList I v).length I.e) H.correct⟩
  exact solve_spec C (Offer.path I v) (Local.Signed.differences (Raw.tree I) v)
    (Offer.scale_pos I) (Offer.scale_bits I) (Offer.nonneg I v m)
    (Offer.numerator_eq I v m) (Offer.integral I v) (Offer.dimension_eq I v).ge H

theorem solver_exists :
    ∃ s : Purchase.Solver, ComputableInPolyTime s Offer.dataEnc Purchase.outputEnc ∧
      Purchase.Solves s := by
  obtain ⟨C⟩ := kernelBound_exists
  exact ⟨solve C Separator.run,solve_time C Separator.run_time,solves C⟩

#print axioms solves
#print axioms solver_exists
end WTAP.Frontier.Active
