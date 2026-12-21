module

public import Uniform.Frontier.PlacementProfile
public import Uniform.Frontier.PlacementTime

@[expose] public section

/-!
The bit-time mark table has the exact prescribed row and column sums.
Every fresh piece adds at most 72 positive entries beyond the support
of the old law. Dividing by the same denominator gives both priorities.
-/
namespace WTAP.Frontier.Placement
open Finset WTAP.Orders

variable {n d : ℕ}

noncomputable def mass (d : ℕ) (u : ℕ) := (u : ℝ) / d

theorem mass_eq (hd : 0 < d) (u : ℕ) : (u : ℝ) = d * mass d u := by
  rw [mass,mul_div_cancel₀ _ (Nat.cast_pos.mpr hd).ne']

theorem entries_eq {I : Type} [Fintype I] (hd : 0 < d) (v : I → ℕ) :
    entries (fun i => mass d (v i)) = (univ.filter fun i => 0 < v i).card := by
  unfold entries
  apply congrArg Finset.card
  ext i
  have hp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [mem_filter,mem_filter]
  change (_ ∧ 0 < (v i : ℝ) / d) ↔ _
  rw [lt_div_iff₀ hp,zero_mul,Nat.cast_pos]

theorem transpose_count (q : Fin n → Bin → ℕ) :
    (∑ i, (univ.filter fun j => 0 < q i j).card) =
      ∑ j, (univ.filter fun i => 0 < q i j).card := by
  have count {I : Type} [Fintype I] (v : I → ℕ) :
      (univ.filter fun i => 0 < v i).card = ∑ i, if 0 < v i then 1 else 0 := by
    rw [← sum_filter, sum_const]
    simp
  rw [sum_congr rfl (fun i _ => count (q i)),sum_congr rfl (fun j _ => count (fun i => q i j))]
  exact sum_comm

structure Valid (d : ℕ) (a k l : Fin n → ℕ) (t : Branch.Row)
    (q : Fin n → Bin → ℕ) : Prop where
  row : ∀ i, ∑ j, q i j = a i
  col : ∀ j, ∑ i, q i j = d / 24
  sparse : (∑ i, (univ.filter fun j => 0 < q i j).card) ≤
    (univ.filter fun i => 0 < a i).card + 72
  coupling : Coupling (fun i => mass d (a i)) width (fun i j => mass d (q i j))
  first : Priority k ahead (fun i => mass d (a i)) width (value t) (fun i j => mass d (q i j))
  last : Priority l behind (fun i => mass d (a i)) width (value t) (fun i j => mass d (q i j))

theorem numerators_spec (hd : 0 < d) (hdv : 24 ∣ d) (a k l : Fin n → ℕ)
    (ha : ∑ i, a i = d) (hk : Function.Injective k) (hl : Function.Injective l)
    (t : Branch.Row) : Valid d a k l t (numerators d a k l t) := by
  let x := fun i => mass d (a i)
  let q := numerators d a k l t
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hx : ∀ i, 0 ≤ x i := fun i => div_nonneg (Nat.cast_nonneg _) hd'.le
  have hs : ∑ i, x i = 1 := by
    simp only [x,mass,div_eq_mul_inv,← sum_mul,← Nat.cast_sum,ha,mul_inv_cancel₀ hd'.ne']
  have hv : Represents d x (List.ofFn a) := by
    refine ⟨List.length_ofFn,fun i => ?_⟩
    rw [Raw.tab_get]
    exact mass_eq hd _
  obtain ⟨Q,hQ,hc,h₁,h₂,hsize⟩ := profile_spec hdv hk hl a hx hs hv t
  have he : Q = fun i j => mass d (q i j) := by
    funext i j
    apply mul_left_cancel₀ hd'.ne'
    exact (hQ i j).symm.trans (mass_eq hd _)
  subst Q
  refine ⟨?_,?_,?_,hc,h₁,h₂⟩
  · intro i
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_sum,mass_eq hd (a i)]
    change ∑ j, (q i j : ℝ) = d * x i
    rw [← hc.rows i,mul_sum]
    exact sum_congr rfl fun j _ => hQ i j
  · intro j
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_sum,width_eq hdv j,← hc.cols j,mul_sum]
    exact sum_congr rfl fun i _ => hQ i j
  · change (∑ i, (univ.filter fun j => 0 < q i j).card) ≤ _
    rw [transpose_count]
    simp only [x,entries_eq hd] at hsize
    exact hsize

theorem run_spec (hd : 0 < d) (hdv : 24 ∣ d) (a k l : Fin n → ℕ)
    (ha : ∑ i, a i = d) (hk : Function.Injective k) (hl : Function.Injective l)
    (t : Branch.Row) :
    ∃ q, run (input d a k l t) = rows q ∧ Valid d a k l t q :=
  ⟨_,run_eq _ _ _ _ _,numerators_spec hd hdv a k l ha hk hl t⟩

#print axioms run_spec
end WTAP.Frontier.Placement
