module

public import Uniform.Frontier.RealOrdersCore
public import Uniform.Frontier.RealOddCore
public import Uniform.Frontier.RealBranchCert

@[expose] public section


/-!
Profile gains and the normalization of the 24-bin certificate.
-/
noncomputable section
namespace WTAP.Orders
open Finset
variable {P : Type*} [Fintype P]
open WTAP.Local

/-! ## Gain function for a profile -/

/-- Equation (13). The front operation automatically clips the supplied length
to the interval from zero to the total mass of the profile. -/
def gain (p : P → ℕ) (m w : P → ℝ) (a D : ℝ) : ℝ :=
  ∑ j, front p m D j * response (a * w j)

theorem gain_nonneg (p : P → ℕ) {m w : P → ℝ}
    (hm : ∀ j, 0 ≤ m j) (hw : ∀ j, 0 ≤ w j) {a : ℝ} (ha : 0 ≤ a) (D : ℝ) :
    0 ≤ gain p m w a D :=
  sum_nonneg fun j _ => mul_nonneg (front_nonneg hm j) (response_nonneg (mul_nonneg ha (hw j)))

@[simp] theorem gain_zero (p : P → ℕ) (m w : P → ℝ) (D : ℝ) :
    gain p m w 0 D = 0 := by
  have h : response 0 = 0 := response_small (by norm_num)
  simp [gain, h]

theorem front_total_clipped {p : P → ℕ} (hp : Function.Injective p)
    {m : P → ℝ} (hm : ∀ j, 0 ≤ m j) (hs : ∑ j, m j = 1) (D : ℝ) :
    ∑ j, front p m D j = min 1 (max 0 D) := by
  rcases le_total 0 D with hd | hd
  · rw [max_eq_right hd, sum_front hp hm hd univ (by intro i _ j _; exact mem_univ j), hs]
  · rw [max_eq_left hd, min_eq_right zero_le_one]
    apply sum_eq_zero
    intro j _
    have hb : 0 ≤ ∑ i ∈ univ.filter (fun i => p i < p j), m i :=
      sum_nonneg fun i _ => hm i
    unfold front
    rw [max_eq_left (sub_nonpos.mpr (hd.trans hb)), min_eq_right (hm j)]

/-- The rise in gain lies between zero and the rise in deficit. -/
theorem gain_lipschitz {p : P → ℕ} (hp : Function.Injective p)
    {m w : P → ℝ} (hm : ∀ j, 0 ≤ m j) (hs : ∑ j, m j = 1)
    (hw : ∀ j, 0 ≤ w j) {a : ℝ} (ha : 0 ≤ a) {D E : ℝ} (h : D ≤ E) :
    0 ≤ gain p m w a E - gain p m w a D ∧ gain p m w a E - gain p m w a D ≤ E-D := by
  have hd : ∀ j, front p m D j ≤ front p m E j :=
    fun _ => min_le_min le_rfl (max_le_max le_rfl (sub_le_sub h le_rfl))
  unfold gain
  rw [← sum_sub_distrib]
  constructor
  · apply sum_nonneg
    intro j _
    rw [← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (hd j)) (response_nonneg (mul_nonneg ha (hw j)))
  · refine le_trans (b := ∑ j, (front p m E j - front p m D j)) ?_ ?_
    · apply sum_le_sum
      intro j _
      rw [← sub_mul]
      exact mul_le_of_le_one_right (sub_nonneg.mpr (hd j)) (response_le_one _)
    rw [sum_sub_distrib, front_total_clipped hp hm hs, front_total_clipped hp hm hs]
    rcases le_total 1 (max 0 D) with hd' | hd'
    · rw [min_eq_left hd', min_eq_left (hd'.trans (max_le_max le_rfl h))]
      linarith
    · rw [min_eq_right hd']
      have hd0 := le_max_left (0:ℝ) D
      have hd1 := le_max_right (0:ℝ) D
      have he := min_le_right (1:ℝ) (max 0 E)
      rcases le_total 0 E with he' | he'
      · rw [max_eq_right he'] at he ⊢
        linarith
      · rw [max_eq_left he'] at he ⊢
        linarith

private theorem response_concave {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1)
    (a b : ℝ) : s * response a + t * response b ≤ response (s*a+t*b) := by
  refine le_min (add_le_add (mul_le_mul_of_nonneg_left (response_le_input a) hs)
    (mul_le_mul_of_nonneg_left (response_le_input b) ht)) (le_min ?_ ?_)
  · linarith only [hst, mul_le_mul_of_nonneg_left (response_le_middle a) hs,
      mul_le_mul_of_nonneg_left (response_le_middle b) ht]
  · linarith only [hst, mul_le_mul_of_nonneg_left (response_le_one a) hs,
      mul_le_mul_of_nonneg_left (response_le_one b) ht]

theorem gain_concave (p : P → ℕ) {m : P → ℝ} (hm : ∀ j, 0 ≤ m j) (w : P → ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1) (a b D : ℝ) :
    s * gain p m w a D + t * gain p m w b D ≤ gain p m w (s*a+t*b) D := by
  unfold gain
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [add_mul, mul_assoc (a := s) (b := a), mul_assoc t b]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (response_concave hs ht hst (a*w j) (b*w j)) (front_nonneg hm j))
  exact le_of_eq (by ring)


end WTAP.Orders

end
namespace WTAP.Orders

noncomputable section
open Finset
open scoped Classical

/-! ## Connecting the two-arm assignment to the strong certificate

For 24 equal length bins, the gain computed by the coverage proof is
literally the finite sum tested in Section 8, including for a reflected arm.
The individual entries do not have to be monotone. -/

private theorem total_prior {n : ℕ} (p : Equiv.Perm (Fin n)) (c : ℝ) (i : Fin n) :
    (∑ _j ∈ univ.filter (fun j => (p j).val < (p i).val), c) = (p i).val * c := by
  calc
    _ = ∑ j : Fin n, if (p j).val < (p i).val then c else 0 := by rw [sum_filter]
    _ = ∑ j : Fin n, if j.val < (p i).val then c else 0 :=
      Equiv.sum_comp p (fun j => if j.val < (p i).val then c else 0)
    _ = ∑ j ∈ range n, if j < (p i).val then c else 0 :=
      Fin.sum_univ_eq_sum_range (fun j => if j < (p i).val then c else 0) n
    _ = _ := by
      have hh : (range n).filter (fun j => j < (p i).val) = range (p i).val := by
        ext j
        simp only [mem_filter, mem_range, and_iff_right_iff_imp]
        exact fun h => lt_trans h (p i).isLt
      rw [← sum_filter, hh, sum_const, card_range, nsmul_eq_mul]

theorem gain24 (p : Equiv.Perm (Fin 24)) (w : Fin 24 → ℝ)
    (v : ℕ → ℝ) (hv : ∀ i, w i = v (p i).val) (a D : ℝ) :
    gain (fun i => (p i).val) (fun _ => 1/24) w a D = Cert.gain v a D := by
  unfold gain Cert.gain
  rw [← Fin.sum_univ_eq_sum_range (fun j =>
    Cert.clip (1/24) (D - j/24) * Cert.response (a*v j)) 24]
  refine sum_equiv p (fun _ => by simp) (fun i _ => ?_)
  unfold front Cert.clip
  rw [total_prior (n := 24) p, hv i, ← mul_div_assoc, mul_one]
  rfl

theorem gain24_forward (w : ℕ → ℝ) (a D : ℝ) :
    gain Fin.val (fun _ => 1/24) (fun i : Fin 24 => w i.val) a D = Cert.gain w a D :=
  gain24 (Equiv.refl _) _ _ (fun _ => rfl) _ _

theorem gain24_reverse (w v : ℕ → ℝ)
    (hv : ∀ j < 24, w j = v (23-j)) (a D : ℝ) :
    gain (fun i : Fin 24 => i.rev.val) (fun _ => 1/24)
      (fun i => w i.val) a D = Cert.gain v a D := by
  refine gain24 Fin.revPerm _ _ ?_ _ _
  intro i
  rw [hv _ i.isLt]
  change v (23 - i.val) = v i.rev.val
  rw [Fin.val_rev]
  congr 1
  omega

theorem mean24 (w : ℕ → ℝ) :
    (∑ i : Fin 24, (1/24:ℝ) * w i.val) = (∑ j ∈ range 24, w j) / 24 := by
  rw [← mul_sum, Fin.sum_univ_eq_sum_range]
  ring

end
end WTAP.Orders

#print axioms WTAP.Orders.gain24_reverse
