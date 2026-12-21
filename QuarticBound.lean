module
public import QuarticData
public import ConvexDrop

/-! # A quartic certificate for the factor 47/25

Both sides of every fork use the same envelope W and bonus 0.04255q.
The lower half of W is the minimum of nine lines. Reflection supplies
the upper half and makes the sum at complementary arguments constant.
The checks in QuarticData verify the two boundary cases. Convexity then
gives the full one-step inequality for all real source and target masses. -/
@[expose] public section
noncomputable section
namespace WTAP.Quartic
open BinaryEnvelope
set_option maxHeartbeats 1500000

/-- The last line also supplies the base case for the minimum. -/
def middle : Line := ⟨348180,211160⟩

def lower : List Line → ℝ → ℝ
  | [], x => middle.eval x
  | L::ls, x => min (L.eval x) (lower ls x)

def low := lower (lines.map Prod.fst)

theorem low_le (t : ℝ) (L : Line) (hl : active L) : low t ≤ L.eval t := by
  unfold low
  unfold active at hl
  generalize lines.map Prod.fst = ls at hl ⊢
  induction ls with
  | nil => simp at hl
  | cons a ls ih =>
    rw [lower]
    rcases List.mem_cons.mp hl with rfl|h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem low_choice (t : ℝ) : ∃ L, active L ∧ low t = L.eval t := by
  have aux (ls : List Line) : ∃ L, (L ∈ ls ∨ L = middle) ∧ lower ls t = L.eval t := by
    induction ls with
    | nil => exact ⟨middle,.inr rfl,rfl⟩
    | cons a ls ih =>
      rw [lower]
      rcases le_total (a.eval t) (lower ls t) with ha|hb
      · exact ⟨a,.inl List.mem_cons_self,min_eq_left ha⟩
      obtain ⟨L,h,e⟩ := ih
      exact ⟨L,h.imp_left (List.mem_cons_of_mem _),(min_eq_right hb).trans e⟩
  obtain ⟨L,h,e⟩ := aux (lines.map Prod.fst)
  refine ⟨L,?_,e⟩
  rcases h with h | rfl
  · exact h
  · decide

theorem low_mono : Monotone low := by
  intro x y h
  obtain ⟨L,hl,e⟩ := low_choice y
  rw [e]
  apply le_trans (low_le x L hl)
  have ha : ∀ l ∈ lines.map Prod.fst, 0 ≤ l.m := by decide
  have hm : (0:ℝ) ≤ L.m := by exact_mod_cast ha L hl
  unfold Line.eval
  linarith only [mul_le_mul_of_nonneg_left h hm]

theorem low_zero : low 0 = 0 := by
  norm_num [low,lower,lines,middle,Line.eval,min_def]

theorem low_mid : low (1/2) = 0.38525 := by
  norm_num [low,lower,lines,middle,Line.eval,min_def]

def W (x : ℝ) := if x ≤ 1/2 then low x else 0.7705 - low (1-x)

theorem W_low {x : ℝ} (h : x ≤ 1/2) : W x = low x := ite_eq_left h

theorem W_high {x : ℝ} (h : 1/2 ≤ x) : W x = 0.7705 - low (1-x) := by
  rcases h.eq_or_lt with he|hl
  · rw [← he,W_low le_rfl,show (1:ℝ)-1/2=1/2 by norm_num,low_mid]
    norm_num
  · exact ite_eq_right hl.not_ge

theorem W_mono : Monotone W := by
  intro x y h
  rcases le_total y (1/2) with hy|hy
  · rw [W_low (h.trans hy),W_low hy]
    exact low_mono h
  rw [W_high hy]
  rcases le_total x (1/2) with hx|hx
  · rw [W_low hx]
    linarith only [low_mono hx,low_mono (show 1-y ≤ 1/2 by linarith),low_mid]
  rw [W_high hx]
  exact sub_le_sub_left (low_mono (sub_le_sub_left h _)) _

theorem W_bound (L : Line) (hL : active L) {x : ℝ} (hx : 1/2 ≤ x) :
    L.dual.eval x ≤ W x := by
  rw [W_high hx,Line.dual_eq]
  exact sub_le_sub_left (low_le _ L hL) _

def side : Side 0.7705 := ⟨W,W_mono.monotoneOn _,
  by rw [W_low (by norm_num),low_zero],
  by rw [W_high (by norm_num),sub_self,low_zero,sub_zero]⟩

theorem compatible : Compatible side side := by
  intro t _
  change W t + W (1-t) ≤ _
  rcases le_total t (1/2) with ht|ht
  · rw [W_low ht,W_high (by linarith : 1/2 ≤ 1-t),sub_sub_cancel]
    linarith
  · rw [W_high ht,W_low (by linarith : 1-t ≤ 1/2)]
    linarith

/-- At zero activation, the envelope dominates the negative derivative. -/
theorem der (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) : D r ≤ W (max (Y r) 0) := by
  obtain ⟨I,c,h,hl,hu⟩ := locate zeroOK r (by norm_num; exact hr.1) (by norm_num; exact hr.2)
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  refine (d_sound (zeroLine c).dual I hb r hl hu).trans
    ((W_bound (zeroLine c) (of_decide_eq_true ha) ?_).trans (W_mono (le_max_left _ _)))
  exact (by norm_num [Y] : (1:ℝ)/2 ≤ Y 1).trans (Y_anti hr.2 le_rfl)

/-- The contribution μa in the bonus cap only requires a derivative bound. -/
theorem rate (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    D r ≤ 0.55475 + W (max (Y r - 0.55475*r) 0) := by
  rcases le_total r 0.32 with h|h
  · have hm := W_mono ((show 1/2 ≤ Z r from
      (by norm_num [Z,Y] : (1:ℝ)/2 ≤ Z 0.32).trans (Z_anti h (by norm_num))).trans
      (le_max_left _ 0))
    rw [W_low le_rfl,low_mid] at hm
    have hd := D_anti hr.1
    rw [show D 0 = 0.7699 by norm_num [D]] at hd
    unfold Z at hm
    linarith only [hd,hm]
  · have hm := W_mono (le_max_right (Y r - 0.55475*r) 0)
    rw [W_low (by norm_num),low_zero] at hm
    linarith only [hm,D_anti h,show D 0.32 ≤ 0.55475 by norm_num [D]]

/-- At equal birth and activation mass, apply one reflected line on the
upper half or a minimizing line on the lower half. -/
theorem diag (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (u : ℝ) (hu : u ∈ Set.Icc r 1) :
    Y r - Y u ≤ (u-r) * W (max (Y r - 0.55475*r) 0) + 0.04255*r := by
  suffices hh : Y r - Y u ≤ (u-r)*W (Z r) + 0.04255*r from
    hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (W_mono (le_max_left _ _)) (sub_nonneg.mpr hu.1)) _)
  rcases le_total (1/2) (Z r) with h|h
  · have hlim : r ≤ 0.436044 := by
      by_contra! h'
      linarith only [h,Z_anti h'.le hr.2,show Z 0.436044 < 1/2 by norm_num [Z,Y]]
    obtain ⟨I,c,ht,hl,hh⟩ := locate equalOK r (by norm_num; exact hr.1)
      (by norm_num; linarith only [hlim])
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
    exact (good_sound _ I _ hb r u hl hh hu.1 hu.2).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left
        (W_bound (equalLine c) (of_decide_eq_true ha) h) (sub_nonneg.mpr hu.1)) _)
  · have hlim : 0.436043 ≤ r := by
      by_contra! h'
      linarith only [h,Z_anti h'.le (by norm_num : (0.436043:ℝ) ≤ 1),
        show 1/2 < Z 0.436043 by norm_num [Z,Y]]
    rw [W_low h]
    obtain ⟨L,hL,hx⟩ := low_choice (Z r)
    rw [hx]
    obtain ⟨item,hit,rfl⟩ := List.mem_map.mp hL
    obtain ⟨I,c,ht,hl,hh⟩ := locate (List.all_eq_true.mp lowerOK _ hit) r
      (by norm_num; linarith only [hlim]) (by norm_num; exact hr.2)
    exact good_sound _ I _ ht r u hl hh hu.1 hu.2

/-- The parameters and the envelope are independent of the tree and the
pair of activation masses. -/
theorem certificate : Certificate 0.7705 0.55475 0.04255 Y := by
  have hc : Continuous Y := by unfold Y; fun_prop
  have hz : Y 0 = 1 := by norm_num [Y]
  have hup : ∀ r ∈ Set.Icc (0:ℝ) 1, Y r ≤ 1 :=
    fun r hr => (Y_anti hr.1 hr.2).trans hz.le
  refine ⟨by norm_num,by norm_num,by norm_num,hc.continuousOn,hup,hz,by norm_num [Y],?_⟩
  let P := fun q : ℝ => 0.04255*q
  have pay (m : ℝ) : Price.Bonus P m :=
    ⟨mul_zero _,fun _ h _ => mul_nonneg (by norm_num) h,
      fun u v _ _ _ => (mul_add _ u v).ge⟩
  have diagonal (m : ℝ) : Diagonal side P Y 0.55475 m := by
    intro q r a hq _ hr ha hh
    exact convexDrop (by norm_num) (by norm_num) (by norm_num) hc hz tangent hup
      W_mono der rate diag hq hr ha hh
  intro m n _ _ hmn
  exact ⟨side,side,P,P,pay m,pay n,by unfold P; linarith,compatible,diagonal m,diagonal n⟩

theorem rounding : BinaryExpansion.BinaryRounding (47/25) := by
  rw [show (47/25:ℝ) = 0.7705 + 2 * 0.55475 by norm_num]
  exact certificate.sliced.binary

#print axioms certificate
#print axioms rounding
end WTAP.Quartic
end
