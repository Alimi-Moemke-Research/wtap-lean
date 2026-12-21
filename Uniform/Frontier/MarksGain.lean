module

public import Uniform.Frontier.MarksLaw
public import Uniform.Frontier.PlacementSpec
public import Uniform.Frontier.RealOrdersGain
public import Uniform.Frontier.RealBranch

@[expose] public section

/-!
The sparse law from the simultaneous placement has the old marginal,
uniform 24-bin profile averages and the required gain on every initial
set in either priority order. Each piece adds at most 72 cells.
-/
namespace WTAP.Frontier.Marks
open Finset Orders
noncomputable section

variable {n p d : ℕ} {x : Fin n → ℕ} {k l : Fin p → Fin n → ℕ}
    {t : Fin p → Branch.Row} {Q : Fin p → Fin n → Fin 24 → ℕ}
    (hd : 0 < d) (hx : ∑ i, x i = d)
    (hv : ∀ a, Placement.Valid d x (k a) (l a) (t a) (Q a))

def law24 := law x Q (fun a => (hv a).row) hd hx

theorem law24_card :
    Fintype.card (law24 hd hx hv).ι ≤ (univ.filter fun i => 0 < x i).card + p*72 := by
  change Fintype.card (Index x Q) ≤ _
  rw [index_card]
  exact batch_count x Q (fun a => (hv a).row) (fun a => (hv a).sparse)

theorem law24_parent (φ : Fin n → ℝ) :
    (law24 hd hx hv).avg (fun z => φ z.1) = ∑ i, Placement.mass d (x i) * φ i :=
  avg_parent x Q (fun a => (hv a).row) hd hx φ

theorem law24_mean (a : Fin p) :
    (law24 hd hx hv).avg (fun z => Placement.value (t a) (z.2 a)) =
      (∑ j ∈ range 24, Branch.w (t a) j) / 24 := by
  rw [law24,avg_mark _ _ _ _ _ a (fun _ => Placement.value (t a)),sum_comm]
  change ∑ j, ∑ i, Placement.mass d (Q a i j) * Placement.value (t a) j = _
  simp only [← sum_mul,(hv a).coupling.cols]
  exact mean24 (Branch.w (t a))

theorem law24_priority (a : Fin p) (A : Finset (Fin n))
    (ψ : ℝ → ℝ) (hψ : MonotoneOn ψ (Set.range (Placement.value (t a))))
    {rank : Fin n → ℕ} {order : Fin 24 → ℕ}
    (hp : Priority rank order (fun i => Placement.mass d (x i)) Placement.width
      (Placement.value (t a)) (fun i j => Placement.mass d (Q a i j))) (hA : Initial rank A) :
    (∑ j, front order Placement.width (∑ i ∈ A, Placement.mass d (x i)) j *
      ψ (Placement.value (t a) j)) ≤
      (law24 hd hx hv).avg (fun z => if z.1 ∈ A then ψ (Placement.value (t a) (z.2 a)) else 0) := by
  rw [law24,avg_mark _ _ _ _ _ a (fun i j => if i ∈ A then ψ (Placement.value (t a) j) else 0),
    sum_comm]
  apply (hp A hA ψ hψ).trans_eq
  have he : univ.filter (fun i => i ∈ A) = A := by ext; simp
  simp only [Placement.mass,mul_ite,mul_zero,← sum_filter,he,sum_mul]

theorem law24_gain (a : Fin p) (A : Finset (Fin n)) {s : ℝ} (hs : 0 ≤ s)
    (row : ℕ → ℝ)
    (hr : (Initial (k a) A ∧ row = Branch.w (t a)) ∨
      (Initial (l a) A ∧ row = Branch.w (Branch.opposite (t a)))) :
    Cert.gain row s (∑ i ∈ A, Placement.mass d (x i)) ≤
      (law24 hd hx hv).avg (fun z => if z.1 ∈ A then
        Local.response (s * Placement.value (t a) (z.2 a)) else 0) := by
  have hm : MonotoneOn (fun y => Local.response (s * y)) (Set.range (Placement.value (t a))) :=
    fun _ _ _ _ h => Local.response_mono (mul_le_mul_of_nonneg_left h hs)
  rcases hr with ⟨h,rfl⟩ | ⟨h,rfl⟩
  · rw [← gain24_forward]
    exact law24_priority hd hx hv a A _ hm (hv a).first h
  · rw [← gain24_reverse _ _ (Branch.reflection (t a))]
    exact law24_priority hd hx hv a A _ hm (hv a).last h

#print axioms law24_card
#print axioms law24_mean
#print axioms law24_gain
end
end WTAP.Frontier.Marks
