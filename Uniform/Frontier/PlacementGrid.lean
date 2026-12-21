module

public import Uniform.Frontier.Placement
public import Uniform.Frontier.RealPlacement

@[expose] public section

/-!
Each prefix and residual is evaluated on the original integer grid,
including the case of overlapping protected prefixes.
-/
namespace WTAP.Frontier.Placement
open Finset WTAP.Orders

variable {n d : ℕ} {x y z : Fin n → ℝ} {a b c : Vec}

structure Represents (d : ℕ) {n : ℕ} (x : Fin n → ℝ) (a : Vec) : Prop where
  len : a.length = n
  get : ∀ i : Fin n, (a.getD i.val 0 : ℝ) = d * x i

theorem cast_diff (u v : ℕ) : ((u - v : ℕ) : ℝ) = max 0 ((u : ℝ) - v) := by
  rcases le_total v u with h|h
  · rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr h))]

theorem Represents.prior_eq (ha : Represents d x a) (k : Fin n → ℕ) (i : Fin n) :
    (prior a (List.ofFn k) i.val : ℝ) =
      d * ∑ j ∈ univ.filter (fun j => k j < k i), x j := by
  have hh : ((List.range a.length).map fun j =>
      if decide ((List.ofFn k).getD j 0 < (List.ofFn k).getD i.val 0) then a.getD j 0 else 0) =
      List.ofFn (fun j : Fin n => if k j < k i then a.getD j.val 0 else 0) := by
    rw [ha.len]
    apply Codec.tabulate
    intro j
    simp only [Raw.tab_get,decide_eq_true_eq]
  rw [prior,hh,List.sum_ofFn,Nat.cast_sum,sum_filter,mul_sum]
  exact sum_congr rfl fun j _ => by by_cases h : k j < k i <;> simp only [h,ite_true,ite_false,ha.get,Nat.cast_zero,mul_zero]

theorem Represents.fill_eq (ha : Represents d x a) (k : Fin n → ℕ)
    {w : ℕ} {v : ℝ} (hw : (w : ℝ) = d * v) :
    Represents d (front k x v) (fill a (List.ofFn k) w) := by
  refine ⟨by simp [fill,ha.len],?_⟩
  intro i
  rw [fill, List.getD_eq_getElem _ _ (by simp [ha.len]),List.getElem_map,List.getElem_range,
    Nat.cast_min,ha.get,cast_diff,hw,ha.prior_eq,front,
    mul_min_of_nonneg _ _ (Nat.cast_nonneg d), mul_max_of_nonneg _ _ (Nat.cast_nonneg d),
    mul_zero,mul_sub]

theorem Represents.spare_eq (ha : Represents d x a) (hb : Represents d y b)
    (hc : Represents d z c) :
    Represents d (fun i => max 0 (x i - y i - z i)) (spare a b c) := by
  refine ⟨by simp [spare,ha.len],?_⟩
  intro i
  rw [spare,List.getD_eq_getElem _ _ (by simp [ha.len]),List.getElem_map,List.getElem_range,
    cast_diff,Nat.cast_add,ha.get,hb.get,hc.get,mul_max_of_nonneg _ _ (Nat.cast_nonneg d),
    mul_zero,mul_sub,mul_sub,sub_add_eq_sub_sub]

theorem Represents.residual_eq (ha : Represents d x a) (hb : Represents d y b)
    (h : ∀ i, 0 ≤ x i - y i) :
    Represents d (fun i => x i - y i) (residual a b) := by
  refine ⟨by simp [residual,ha.len],?_⟩
  intro i
  rw [residual,List.getD_eq_getElem _ _ (by simp [ha.len]),List.getElem_map,List.getElem_range,
    cast_diff,ha.get,hb.get,← mul_sub,max_eq_right (mul_nonneg (Nat.cast_nonneg d) (h i))]

noncomputable def width (_ : Bin) : ℝ := 1/24

theorem width_eq (hd : 24 ∣ d) (i : Bin) :
    ((d / 24 : ℕ) : ℝ) = d * width i := by
  rw [Nat.cast_div_charZero hd]
  simp [width,div_eq_mul_inv]

theorem quota_eq (hd : 24 ∣ d) (p : Bin → ℕ) (s : Finset Bin) (i : Bin) :
    ((quota p s i * (d / 24) : ℕ) : ℝ) = d * protect p width s i := by
  rw [Nat.cast_mul,width_eq hd i]
  simp only [quota,protect,width,sum_const,nsmul_eq_mul]
  ring

def state (d : ℕ) (a : Vec) (k l : Fin n → ℕ) : Frame :=
  (d / 24,a,List.ofFn k,List.ofFn l)

theorem Represents.slice_eq (ha : Represents d x a) (hd : 24 ∣ d)
    (k l : Fin n → ℕ) (s : Finset Bin) (i : Bin) :
    Represents d (taken k l x (protect ahead width s i) (protect behind width s i) (width i))
      (slice s i (state d a k l)) :=
  (ha.spare_eq (ha.fill_eq k (quota_eq hd ahead s i))
    (ha.fill_eq l (quota_eq hd behind s i))).fill_eq k (width_eq hd i)

#print axioms Represents.slice_eq
end WTAP.Frontier.Placement
