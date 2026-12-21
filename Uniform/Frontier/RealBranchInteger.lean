module

public import Cert.Integer
public import Uniform.Frontier.RealBranchCert

@[expose] public section


/-!
# Soundness of the executable integer test

The integer test uses small lookup tables for gain bins and a running
minimum. We prove that returning true implies every analytic knot and
chord inequality used in the proof. Neither the parser nor any specific
run of the checker is a premise of this soundness theorem.
-/

namespace WTAP.Cert.IntCheck
open Finset

private theorem sumI_eq (n : ℕ) (f : ℕ → ℤ) :
    sumI n f = ∑ j ∈ range n, f j := by
  unfold sumI
  rw [← List.sum_toFinset f List.nodup_range]
  apply sum_congr _ (fun _ _ => rfl)
  ext j
  simp

private theorem clip_bin (t : ℤ) (j : ℕ) (hj : j < 24) :
    min width (max 0 (t - (j:ℤ)*width)) =
    min width (max 0 (min C (max 0 t) - (j:ℤ)*width)) := by
  unfold width C
  omega

private theorem linear_fast (w : Array Int) (D : ℤ) (h : ℕ) :
    let t := min C (max 0 D)
    let j := (t/width).toNat
    linearPart w D h = width * sumI j (fun k => rate w k h) +
      (t - (j:Int)*width) * (if j < 24 then rate w j h else 0) := by
  intro t j
  have hj : j ≤ 24 := by unfold j t width C; omega
  have hleft : j * width ≤ t := by unfold j t width C; omega
  have hright : t < (j + 1 : ℤ) * width := by unfold j t width C; omega
  let v (k : ℕ) := min width (max 0 (D - (k:Int)*width)) * rate w k h
  have hpre : ∑ k ∈ range j, v k = width * sumI j (fun k => rate w k h) := by
    rw [sumI_eq, mul_sum]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    have hk'' := lt_of_lt_of_le hk' hj
    unfold v
    rw [clip_bin D k hk'', min_eq_left]
    exact le_trans (show width ≤ t - (k:ℤ)*width by unfold width at *; omega) (le_max_right _ _)
  unfold linearPart
  rw [sumI_eq]
  change ∑ k ∈ range 24, v k = _
  rcases hj.eq_or_lt with he|hl
  · rw [← he, ite_eq_right (by omega), mul_zero, add_zero]
    exact hpre
  · have cut : ∑ k ∈ range 24, v k = ∑ k ∈ range (j+1), v k := by
      symm
      apply sum_subset (range_mono (show j+1 ≤ 24 by omega))
      intro k hk hn
      have hk' := mem_range.mp hk
      have hnk : j+1 ≤ k := by simpa [mem_range] using hn
      unfold v
      rw [clip_bin D k hk', max_eq_left, min_eq_right (by decide : 0 ≤ width), zero_mul]
      change t - (k:ℤ)*width ≤ 0
      unfold width at *
      omega
    rw [cut, sum_range_succ, hpre, ite_eq_left hl]
    unfold v
    rw [clip_bin D j hl, max_eq_right (sub_nonneg.mpr hleft), min_eq_right]
    change t - (j:ℤ)*width ≤ width
    unfold width at *
    omega

private theorem evaluate_prepare (r : Row) (Y x : ℤ) (h : ℕ) (hh : h ≤ 256) (cap : ℤ) :
    evaluate (prepare (table r) Y x) h cap =
      linearPart r.w (Y-x) h * 273679 + min cap (curve r.p x * 2457600000) := by
  have hj : ((min C (max 0 (Y-x)))/width).toNat < 25 := by unfold width C; omega
  have hh' : h < 257 := by omega
  rw [linear_fast]
  simp only [evaluate, prepare, table, Array.getElem?_ofFn, dite_eq_left hj, Option.getD_some,
    slice, readAt, dite_eq_left hh']

private theorem fold_bound {α : Type} (f : α → ℤ) (l : List α) (m : ℤ) :
    l.foldl (fun low c => min low (f c)) m ≤ m ∧
    ∀ c ∈ l, l.foldl (fun low c => min low (f c)) m ≤ f c := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons]
    have h := ih (min m (f a))
    refine ⟨h.1.trans (min_le_left _ _), ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with he|hc'
    · exact he.symm ▸ h.1.trans (min_le_right _ _)
    · exact h.2 c hc'

private theorem line_bound (rs : List Row) (r : Row) (hr : r ∈ rs)
    (u : Array Int) (i h : ℕ) (hh : h ≤ 256)
    (x : ℤ) (hx : x ∈ points (readAt u i + step*i) i r.Q) :
    readAt (line (rs.map table) u i) h ≤
      linearPart r.w (readAt u i + step*i-x) h * 273679 +
        min (105092736 * E * (h:ℤ)) (curve r.p x * 2457600000) := by
  let Y := readAt u i + step*i
  let cap := 105092736 * E * (h:ℤ)
  have hc : prepare (table r) Y x ∈ tasks (rs.map table) Y i :=
    List.mem_flatMap.mpr ⟨table r,List.mem_map.mpr ⟨r, hr, rfl⟩,List.mem_map.mpr ⟨x,hx,rfl⟩⟩
  have hb := (fold_bound (fun c => evaluate c h cap)
    (tasks (rs.map table) Y i) (2*C*E)).2 _ hc
  rw [evaluate_prepare r Y x h hh] at hb
  have hh' : h < 257 := by omega
  unfold line readAt
  rw [Array.getElem?_ofFn, dite_eq_left hh']
  exact hb


noncomputable section

def weight (r : Row) (j : ℕ) : ℝ := (readAt r.w j : ℝ) / 100000

def pay (r : Row) (j : ℕ) : ℝ := (readAt r.p j : ℝ) / 1000000

def pot (u : Array Int) (i : ℕ) : ℝ := (readAt u i : ℝ) / 49152000000

def mu : ℝ := 547358 / 1000000

/-- The lower-bound matrix, in units of one. -/
def bounds (rs : List Row) (u : Array Int) (i h : ℕ) : ℝ :=
  (readAt (line (rs.map table) u i) h : ℝ) / 2066207263948800000000000

private theorem rate_scale (r : Row) (j h : ℕ) :
    (rate r.w j h : ℝ) = 153600000 * response (coarse h * weight r j) := by
  unfold rate response coarse weight
  simp only [Int.cast_min, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_natCast]
  rw [mul_min_of_nonneg _ _ (by norm_num), mul_min_of_nonneg _ _ (by norm_num)]
  congr 1
  · ring
  · congr 1 <;> ring

private theorem gain_scale (r : Row) (h : ℕ) (D : ℤ) :
    (linearPart r.w D h : ℝ) =
      7549747200000000000 * gain (weight r) (coarse h) (D / 49152000000) := by
  unfold linearPart gain
  rw [sumI_eq, Int.cast_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  have hb : (↑(min width (max 0 (D - (j:ℤ)*width))) : ℝ) =
      49152000000 * clip (1/24) ((D:ℝ)/49152000000 - j/24) := by
    unfold width clip
    rw [mul_min_of_nonneg _ _ (by norm_num), mul_max_of_nonneg _ _ (by norm_num)]
    simp only [Int.cast_min, Int.cast_max, Int.cast_mul, Int.cast_natCast, Int.cast_zero,
      Int.cast_ofNat, Int.cast_sub]
    congr 1
    · norm_num
    · congr 1 <;> ring
  rw [Int.cast_mul, hb, rate_scale]
  ring

private theorem curve_scale (r : Row) (x : ℤ) :
    (curve r.p x : ℝ) =
      840741888000000 * bonus (pay r) (x / 26903740416) := by
  unfold curve bonus
  rw [sumI_eq, Int.cast_add, Int.cast_sum, mul_add, mul_sum]
  congr 1
  · unfold knot pay
    rw [Int.cast_mul,Int.cast_ofNat]
    ring
  · apply sum_congr rfl
    intro j _
    have hb : (↑(min knot (max 0 (x - (j:ℤ)*knot))) : ℝ) =
        840741888 * clip 1 (32*((x:ℝ)/26903740416) - j) := by
      unfold knot clip
      rw [mul_min_of_nonneg _ _ (by norm_num), mul_max_of_nonneg _ _ (by norm_num)]
      simp only [Int.cast_min, Int.cast_max, Int.cast_mul, Int.cast_natCast, Int.cast_zero,
        Int.cast_ofNat, Int.cast_sub]
      congr 1
      · norm_num
      · congr 1 <;> ring
    rw [Int.cast_mul, Int.cast_sub, hb]
    unfold pay
    ring

private theorem loss_scale (r : Row) (h : ℕ) (Y x : ℤ) :
    (↑(linearPart r.w (Y-x) h * 273679 +
      min (105092736 * E * (h:ℤ)) (curve r.p x * 2457600000)) : ℝ) =
      2066207263948800000000000 *
      loss (weight r) (pay r) mu (Y / 49152000000) (coarse h) (x / 26903740416) := by
  unfold loss E
  rw [mul_add 2066207263948800000000000, mul_min_of_nonneg _ _ (by norm_num)]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_min, Int.cast_ofNat, Int.cast_natCast,
    gain_scale r, Int.cast_sub, curve_scale r]
  congr 1
  · rw [show (Y:ℝ)/49152000000 - mu*(x/26903740416) = (Y-x)/49152000000 by unfold mu; ring]
    ring
  · unfold coarse mu
    congr 1 <;> ring


private theorem coord_knot (i Q : ℕ) (Y : ℤ)
    (q : ℝ) (hq : q ∈ knots mu ((Y:ℝ) / 49152000000) (min (node i) ((Q:ℝ)/32)))
    (hq0 : 0 ≤ q) (hq1 : q ≤ min (node i) ((Q:ℝ)/32)) :
    ∃ x ∈ points Y i Q, q = (x:ℝ) / 26903740416 := by
  let b := min (step*(i:ℤ)) (knot*(Q:ℤ))
  let a := (List.range 33).map fun j : ℕ => knot * (j:Int)
  let d := (List.range 25).map fun j : ℕ => Y - width * (j:Int)
  have he : min (node i) ((Q:ℝ)/32) = (b:ℝ) / 26903740416 := by
    unfold b node knot step
    simp only [Int.cast_min, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    rw [← min_div_div_right (by norm_num)]
    congr 1 <;> ring
  have lift (x : ℤ) (hx : x ∈ (0 :: b :: a ++ d))
      (hs : q = (x:ℝ) / 26903740416) :
      ∃ x ∈ points Y i Q, q = (x:ℝ) / 26903740416 := by
    refine ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, hs⟩
    apply decide_eq_true
    rw [hs] at hq0
    rw [he, hs] at hq1
    have hl : (0:ℝ) ≤ x := by linarith only [hq0]
    have hu : (x:ℝ) ≤ b := by linarith only [hq1]
    exact ⟨by exact_mod_cast hl, Int.cast_le.mp hu⟩
  simp only [knots, mem_union, mem_insert, mem_singleton, mem_image, mem_range] at hq
  rcases hq with ((h|h)|⟨j,hj,h⟩)|⟨j,hj,h⟩
  · exact lift 0 (by simp) (by rw [h]; norm_num)
  · exact lift b (by simp) (h.trans he)
  · refine lift (knot * (j:ℤ)) ?_ ?_
    · have ha : knot * (j:ℤ) ∈ a := List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
      simp [ha]
    · rw [← h]
      unfold knot
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
      ring
  · refine lift (Y - width * (j:ℤ)) ?_ ?_
    · have hd : Y - width * (j:ℤ) ∈ d := List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
      simp [hd]
    · rw [← h]
      unfold mu width
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
      ring

/-- The construction alone makes every candidate test true. -/
theorem knot_tests (rs : List Row) (u : Array Int) (r : Row) (hr : r ∈ rs) :
    KnotTests (weight r) (pay r) mu ((r.Q:ℝ)/32) (pot u) (bounds rs u) := by
  intro i _ h hh Y B q hq h0 h1
  let Y' := readAt u i + step*i
  have he : Y = (Y':ℝ) / 49152000000 := by
    unfold Y pot node mu Y' step
    simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    ring
  rw [he] at hq
  obtain ⟨x, hx, ex⟩ := coord_knot i r.Q Y' q hq h0 h1
  have boundR : (readAt (line (rs.map table) u i) h : ℝ) ≤
      (↑(linearPart r.w (Y'-x) h * 273679 +
        min (105092736 * E * (h:ℤ)) (curve r.p x * 2457600000)) : ℝ) :=
    Int.cast_le.mpr (line_bound rs r hr u i h hh x hx)
  rw [loss_scale r h Y' x] at boundR
  rw [ex, he, bounds, div_le_iff₀ (by norm_num), mul_comm]
  exact boundR


private theorem pair_ok (rs : List Row) (u : Array Int)
    (ht : check rs u = true) (i j : ℕ) (hij : i < j) (hj : j ≤ 16384) :
    pair u (line (rs.map table) u i) i (j-i) = true := by
  have hc := (Bool.and_eq_true_iff.mp ht).2
  have hs := List.all_eq_true.mp hc i (List.mem_range.mpr (by omega))
  unfold source at hs
  have hd := List.all_eq_true.mp hs (j-i-1) (List.mem_range.mpr (by omega))
  rw [show j-i-1+1 = j-i by omega] at hd
  exact hd

/-- All 134,225,920 exact inequalities in (20) follow from acceptance. -/
theorem chord_tests (rs : List Row) (u : Array Int)
    (ht : check rs u = true) : ChordTests mu (pot u) (bounds rs u) := by
  intro i j hij hj d h s
  let b := line (rs.map table) u i
  have checked := pair_ok rs u ht i j hij hj
  simp only [pair, decide_eq_true_eq] at checked
  have le : 64 * ((readAt u i - readAt u (i+d) - d*step)*E + d*margin) ≤
      (s:ℤ)*readAt b (h-1) + (64-(s:ℤ))*readAt b h :=
    checked
  rw [show i+d=j by unfold d; omega] at le
  have leR := (Int.cast_le (R := ℝ)).mpr le
  unfold step E margin at leR
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] at leR
  change (readAt u i : ℝ) / 49152000000 - (readAt u j : ℝ) / 49152000000 -
      (547358 / 1000000) * (d:ℝ) / 16384 + 7 * d / (2 * (16384:ℝ)^2) ≤
     ((s:ℝ) * ((readAt b (h-1) : ℝ) / 2066207263948800000000000) +
      (64-(s:ℝ)) * ((readAt b h : ℝ) / 2066207263948800000000000)) / 64
  linarith only [leR]

theorem endpoints (u : Array Int) (he : ends u = true) :
    pot u 0 = 1 ∧ pot u 16384 ≤ -(48711/1000000) ∧
    ∀ i < 16384, 0 ≤ pot u i - pot u (i+1) ∧ pot u i - pot u (i+1) ≤ 1.4/16384 := by
  obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp he
  obtain ⟨h0,hN⟩ := of_decide_eq_true hl
  refine ⟨?_,?_,?_⟩
  · rw [pot, h0]
    unfold C
    norm_num
  · have hN' : (readAt u 16384 : ℝ) ≤ -2394243072 := by exact_mod_cast hN
    unfold pot
    linarith
  · intro i hi
    have hs := List.all_eq_true.mp hr i (List.mem_range.mpr hi)
    have h : 0 ≤ readAt u i - readAt u (i+1) ∧ readAt u i - readAt u (i+1) ≤ 4200000 :=
      of_decide_eq_true hs
    have hu : 0 ≤ (readAt u i : ℝ) - readAt u (i+1) ∧
        (readAt u i : ℝ) - readAt u (i+1) ≤ 4200000 := by exact_mod_cast h
    unfold pot
    constructor <;> linarith

/-- Main reduction from the executable check to (16) and the analytic
value needed in Lemma 8.1. No ordering or positivity of the row data
is used in this reduction. Those checks enter the interpolation lemma. -/
theorem sound (rs : List Row) (u : Array Int) (ht : check rs u = true) :
    pot u 0 = 1 ∧ pot u 16384 ≤ -(48711/1000000) ∧
    (∀ i < 16384, 0 ≤ pot u i - pot u (i+1) ∧ pot u i - pot u (i+1) ≤ 1.4/16384) ∧
    ∀ r ∈ rs, ∀ i j : ℕ, i < j → j ≤ 16384 →
      ∀ q : ℝ, 0 ≤ q → q ≤ node i → q ≤ (r.Q:ℝ)/32 →
        let a := node j - node i
        pot u i - mu*a - gain (weight r) a (pot u i + mu*(node i-q)) -
          min (mu*a) (bonus (pay r) q) + 3.5*a/16384 ≤ pot u j := by
  obtain ⟨h0,hN,hs⟩ := endpoints u (Bool.and_eq_true_iff.mp ht).1
  refine ⟨h0,hN,hs,?_⟩
  intro r hr
  exact grid_step (weight r) (pay r) mu ((r.Q:ℝ)/32) (pot u) (bounds rs u)
    (by unfold mu; norm_num) (chord_tests rs u ht) (knot_tests rs u r hr)

end
#print axioms sound

end WTAP.Cert.IntCheck

