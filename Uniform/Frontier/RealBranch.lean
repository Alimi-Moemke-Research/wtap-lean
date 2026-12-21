module

public import Uniform.Frontier.RealBranchGrid

@[expose] public section


/-!
# Branch choices and checks for the concrete profile table

The parameter table appears once, with its native integer units. Four
constructors enumerate the 49 oriented rows in Table 1. The checks use
kernel reduction on natural numbers. The large potential and knot
comparisons are separate inputs to the scalar theorem at the end.
-/

namespace WTAP.Branch

open Finset

private def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => total f j + f j

private def bonusOK (t : Row) : Bool :=
  ((table t).length == K t + 1) && (rawP t 0 == 0) &&
  (List.range (K t + 1)).all fun i =>
    (List.range (K t + 1 - i)).all fun j =>
      decide (rawP t i + rawP t j ≤ rawP t (i+j))

private def profileOK (t : Row) : Bool :=
  ((profile t).length == 24) && decide (total (rawW t) 24 ≤ 1852662) &&
    (List.range 24).all fun j =>
      decide (rawW t j ≤ 207799) && (rawW t j == rawW (opposite t) (23-j))

private def couplingOK (b : Fin 16) : Bool :=
  decide (rawP (.heavy b) (A b) + rawP (.light b) (32-A b) ≤ 48711) &&
  decide (rawP (.heavy b) (A b + 1) + rawP (.light b) (31-A b) ≤ 48711)

set_option maxHeartbeats 1500000 in
private theorem bonuses : ∀ t, bonusOK t = true := by
  intro t
  cases t with
  | base => decide +kernel
  | heavy b => exact (by decide +kernel : ∀ b, bonusOK (.heavy b) = true) b
  | light b => exact (by decide +kernel : ∀ b, bonusOK (.light b) = true) b
  | same b => exact (by decide +kernel : ∀ b, bonusOK (.light b) = true) b

set_option maxHeartbeats 1500000 in
private theorem profiles : ∀ t, profileOK t = true := by
  intro t
  cases t with
  | base => decide +kernel
  | heavy b => exact (by decide +kernel : ∀ b, profileOK (.heavy b) = true) b
  | light b => exact (by decide +kernel : ∀ b, profileOK (.light b) = true) b
  | same b => exact (by decide +kernel : ∀ b, profileOK (.same b) = true) b

private theorem couplings : ∀ b, couplingOK b = true := by decide +kernel
private theorem base_budget : rawP .base 32 ≤ 48711 := by decide +kernel


private theorem checked_bonus (t : Row) :
    rawP t 0 = 0 ∧ ∀ i j, i+j ≤ K t → rawP t i + rawP t j ≤ rawP t (i+j) := by
  have hb := bonuses t
  simp only [bonusOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at hb
  exact ⟨hb.1.2, fun i j h => hb.2 i (by omega) j (by omega)⟩

private theorem checked_profile (t : Row) :
    total (rawW t) 24 ≤ 1852662 ∧
    ∀ j < 24, rawW t j ≤ 207799 ∧ rawW t j = rawW (opposite t) (23-j) := by
  have hv := profiles t
  simp only [profileOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at hv
  exact ⟨hv.1.2, hv.2⟩

noncomputable section

/-- All 49 rows meet the assumptions on the bonus at all their grid points. -/
theorem tests (t : Row) : Grid.BonusTests (K t) (p t) where
  size := (limits t).2
  zero := by simp [p, (checked_bonus t).1]
  nonneg := fun j _ => div_nonneg (Nat.cast_nonneg _) (by norm_num)
  super := by
    intro i j h
    have hc : (rawP t i : ℝ) + rawP t j ≤ rawP t (i+j) := by
      exact_mod_cast (checked_bonus t).2 i j h
    unfold p
    linarith only [hc]

theorem height (t : Row) : ∀ j < 24, 0 ≤ w t j ∧ w t j ≤ 2.5 := by
  intro j hj
  have hc : (rawW t j : ℝ) ≤ 207799 := by exact_mod_cast ((checked_profile t).2 j hj).1
  unfold w
  exact ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num), by linarith only [hc]⟩

theorem reflection (t : Row) (j : ℕ) (hj : j < 24) : w t j = w (opposite t) (23-j) := by
  rw [w, ((checked_profile t).2 j hj).2]
  rfl

private theorem total_eq (t : Row) (j : ℕ) :
    ∑ i ∈ range j, w t i = (total (rawW t) j : ℝ) / 100000 := by
  induction j with
  | zero => simp [total]
  | succ j ih =>
    rw [sum_range_succ, ih, total, Nat.cast_add, add_div]
    rfl

theorem average (t : Row) : (∑ i ∈ range 24, w t i) / 24 ≤ 0.771944 := by
  have hc : (total (rawW t) 24 : ℝ) ≤ 1852662 := by exact_mod_cast (checked_profile t).1
  rw [total_eq]
  linarith only [hc]

theorem domain (t : Row) : Q t ≤ (K t : ℝ)/32 :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (limits t).1) (by norm_num)

/-- A concrete branch check needs only the large knot and potential
comparisons. All the small per-row checks have already been discharged. -/
theorem row_step {z : ℕ → ℝ} {L : ℕ → ℕ → ℝ}
    (hz : Grid.PotentialTests 0.547358 0.048711 z L)
    (hk : ∀ t : Row, Cert.KnotTests (w t) (p t) 0.547358 (Q t) z L)
    (t : Row) (r q a : ℝ) (hq : 0 ≤ q) (hqr : q ≤ r) (hQ : q ≤ Q t)
    (ha : 0 ≤ a) (hra : r + a ≤ 1) :
    Grid.Z z r - 0.547358*a - Cert.gain (w t) a (Grid.Z z r + 0.547358 * (r-q)) -
      min (0.547358*a) (Cert.bonus (p t) q) ≤ Grid.Z z (r+a) :=
  Grid.step_of_tests (by norm_num) (by norm_num) hz (height t) (tests t)
    (domain t) (hk t) r q a hq hqr hQ ha hra


/-! ## Allocating the shared bonus cap at any fork -/

theorem P_zero (t : Row) : P t 0 = 0 := (tests t).at_zero (Cert.bonus_on_cell _)

theorem P_nonneg (t : Row) (x : ℝ) (hx : 0 ≤ x) (h : x ≤ Q t) : 0 ≤ P t x :=
  (tests t).nonnegative (Cert.bonus_on_cell _) x hx (h.trans (domain t))

theorem P_super (t : Row) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x+y ≤ Q t) : P t x + P t y ≤ P t (x+y) :=
  (tests t).superadditive (Cert.bonus_on_cell _) x y hx hy (h.trans (domain t))

/-- Aggregation also works on the larger domain K/32 of the symmetric row. -/
theorem sum_budget {ι : Type*} (t : Row) (s : Finset ι) (m : ι → ℝ)
    (hm : ∀ i, 0 ≤ m i) (x : ℝ) (hx : x ≤ (K t:ℝ)/32) (hs : ∑ i ∈ s, m i ≤ x) :
    ∑ i ∈ s, P t (m i) ≤ P t x := by
  classical
  have hc : ∑ i ∈ s, m i ≤ (K t:ℝ)/32 := hs.trans hx
  have base : ∑ i ∈ s, P t (m i) ≤ P t (∑ i ∈ s, m i) := by
    clear hs
    induction s using Finset.induction_on with
    | empty => simp [P_zero]
    | @insert i s hi ih =>
      rw [sum_insert hi] at hc
      rw [sum_insert hi, sum_insert hi]
      have hsum : ∑ j ∈ s, m j ≤ (K t : ℝ)/32 :=
        (le_add_of_nonneg_left (hm i)).trans hc
      apply (add_le_add (le_refl _) (ih hsum)).trans
      exact (tests t).superadditive (Cert.bonus_on_cell _) _ _ (hm i)
        (sum_nonneg (fun j _ => hm j)) hc
  exact base.trans ((tests t).monotone (Cert.bonus_on_cell _) _ _
    (sum_nonneg (fun j _ => hm j)) hs hx)

theorem base_limit : P .base 1 ≤ 0.048711 := by
  have hb : (rawP .base 32 : ℝ) ≤ 48711 := by exact_mod_cast base_budget
  have h := Grid.AffineBonus.knot (Cert.bonus_on_cell (p .base)) 32 (by decide)
  norm_num at h
  unfold P
  rw [h, p]
  linarith only [hb]

theorem coupled_limit (b : Fin 16) (t : ℝ)
    (hlo : (A b : ℝ) / 32 ≤ t) (hhi : t ≤ ((A b : ℝ)+1) / 32) :
    P (.heavy b) t + P (.light b) (1-t) ≤ 0.048711 := by
  have ht := couplings b
  simp only [couplingOK, Bool.and_eq_true, decide_eq_true_eq] at ht
  have he₀ : (rawP (.heavy b) (A b) : ℝ) + rawP (.light b) (32-A b) ≤ 48711 := by
    exact_mod_cast ht.1
  have he₁ : (rawP (.heavy b) (A b + 1) : ℝ) + rawP (.light b) (31-A b) ≤ 48711 := by
    exact_mod_cast ht.2
  exact Grid.coupled (A_bounds b).2 (Cert.bonus_on_cell (p (.heavy b)))
    (Cert.bonus_on_cell (p (.light b)))
    (by unfold p; linarith only [he₀]) (by unfold p; linarith only [he₁]) t hlo hhi

/-- At the shared mesh boundaries and at 1 use the convention of the
interpolant. -/
theorem heavy_bin (x : ℝ) (hx : 1/2 < x) (hx' : x ≤ 1) :
    ∃ b : Fin 16, (A b : ℝ) / 32 ≤ x ∧ x ≤ ((A b : ℝ)+1) / 32 := by
  let i := Grid.cell 32 x
  have hi : i < 32 := Grid.cell_lt (by decide) x
  have ht := Grid.coord (by decide : 0 < 32) x
  have hw := Grid.weight_nonneg 32 (show 0 ≤ x by linarith only [hx])
  have hw' := Grid.weight_le_one (by decide : 0 < 32) hx'
  change x = (i:ℝ) / (↑(32:ℕ) : ℝ) + Grid.weight 32 x * (1 / (↑(32:ℕ) : ℝ)) at ht
  rw [Nat.cast_ofNat] at ht
  have hu : x ≤ ((i:ℝ)+1)/32 := by linarith only [ht, hw']
  have hl : (i:ℝ)/32 ≤ x := by linarith only [ht, hw]
  have hi' : 16 ≤ i := by
    have hh : (15:ℝ) < i := by linarith only [hx, hu]
    exact_mod_cast hh
  let b : Fin 16 := ⟨i-16, by omega⟩
  have he : A b = i := by unfold A b; simp; omega
  exact ⟨b, by rw [he]; exact hl, by rw [he]; exact hu⟩

theorem Chosen.compatible {ι : Type*} [Fintype ι] {m : ι → ℝ} {t : ι → Row}
    (ht : Chosen m t) (i j : ι) (hne : i ≠ j) (l : ℕ) (hl : l < 24) :
    w (variant (t i) (isLight (t j))) l = w (variant (t j) (isLight (t i))) (23-l) := by
  rw [reflection _ _ hl, ht.pairs i j hne]

/-- §7.1. Any finite vector of nonnegative incoming branch masses with
sum at most one admits compatible profiles and a joint bonus budget. -/
theorem choose {ι : Type*} [Fintype ι] (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (htot : ∑ i, m i ≤ 1) : ∃ t, Chosen m t := by
  classical
  by_cases hh : ∃ i, 1/2 < m i
  · obtain ⟨i,hi⟩ := hh
    let s := (univ : Finset ι).erase i
    have eq : m i + ∑ j ∈ s, m j = ∑ j, m j := add_sum_erase _ _ (mem_univ i)
    have hsum : ∑ j ∈ s, m j ≤ 1 - m i := by linarith only [htot,eq]
    have hi' : m i ≤ 1 := by
      have hh : 0 ≤ ∑ j ∈ s, m j := sum_nonneg (fun j _ => hm j)
      linarith only [hh, hsum]
    obtain ⟨b,hlo,hhi⟩ := heavy_bin (m i) hi hi'
    have hlim : 1 - m i ≤ (↑(32-A b) : ℝ) / 32 := by
      rw [Nat.cast_sub (A_bounds b).2.le, Nat.cast_ofNat]
      linarith only [hlo]
    let t (j : ι) : Row := if j = i then .heavy b else .light b
    have ti : t i = .heavy b := ite_eq_left rfl
    refine ⟨t, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        rw [ti]
        simpa [Q, cap] using hhi
      · have hmj : m j ≤ ∑ j ∈ s, m j :=
          single_le_sum (f := m) (fun j _ => hm j) (mem_erase.mpr ⟨hj, mem_univ j⟩)
        rw [show t j = .light b from ite_eq_right hj]
        exact hmj.trans (hsum.trans hlim)
    · have hL : ∑ j ∈ s, P (t j) (m j) ≤ P (.light b) (1 - m i) := by
        have hsum' := sum_budget (.light b) s m hm (1-m i) hlim hsum
        refine le_trans (le_of_eq ?_) hsum'
        apply sum_congr rfl
        intro j hj
        rw [show t j = .light b from ite_eq_right (mem_erase.mp hj).1]
      rw [← add_sum_erase _ _ (mem_univ i), ti]
      exact (add_le_add (le_refl _) hL).trans (coupled_limit b (m i) hlo hhi)
    · intro j l hne
      by_cases hj : j = i
      · subst j
        rw [ti, show t l = .light b from ite_eq_right (Ne.symm hne)]
        rfl
      · rw [show t j = .light b from ite_eq_right hj]
        by_cases hl : l = i
        · subst l
          rw [ti]
          rfl
        · rw [show t l = .light b from ite_eq_right hl]
          rfl
  · refine ⟨fun _ => .base, ?_, ?_, ?_⟩
    · intro i
      have : m i ≤ 1/2 := le_of_not_gt (fun hi => hh ⟨i, hi⟩)
      change m i ≤ Q .base
      norm_num [Q,cap]
      linarith
    · exact (sum_budget .base univ m hm 1 (by norm_num [K]) htot).trans base_limit
    · exact fun _ _ _ => rfl

#print axioms P_nonneg
#print axioms row_step
#print axioms average
#print axioms choose

end
end WTAP.Branch
