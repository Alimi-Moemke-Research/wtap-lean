module

public import Uniform.Frontier.BinarySliceKernel
public import Uniform.Frontier.BinarySliceGrid
public import Uniform.Frontier.BinaryEnumerate

@[expose] public section


/-! The two endpoints of a restricted activation interval are still
ordinary bonus knots or the right endpoint of the source cell. -/
namespace WTAP.BinaryEnvelope

private theorem mem_between {lo hi i : ℕ} (hl : lo ≤ i) (hh : i ≤ hi) :
    i ∈ between lo hi := by
  apply List.mem_range'.mpr
  exact ⟨i-lo,by omega,by omega⟩

private theorem mem_envelopeRange {M C W L H k : ℕ} {a t : ℤ}
    (hm : 0 < M) (hc : 0 < C) (hk : k ≤ W)
    (hl : L*t ≤ (a - k*C)*M) (hh : (a - k*C)*M ≤ H*t) :
    k ∈ envelopeRange M C W L H a t := by
  have hp := mul_pos (Int.natCast_pos.mpr hm) (Int.natCast_pos.mpr hc)
  apply mem_between
  · apply Int.toNat_le.mpr
    apply Int.ediv_le_of_le_mul hp
    linarith
  · refine le_min hk ?_
    have h : (k : ℤ) ≤ (M*a - L*t)/(M*C : ℤ) := by
      apply (Int.le_ediv_iff_mul_le hp).mpr
      linarith
    omega

private theorem Data.restrict_check (d : Data) (L U b : ℕ) (s : Bool)
    (check : ℕ → ℤ → ℤ → Bool) (i : ℕ) (x t : ℤ) (ht : 0 < t)
    (h : L*d.N ≤ (i+1)*d.M → L*t ≤ x*d.M → x*d.M ≤ (min U (d.cap b s) : ℕ)*t →
      x*d.N ≤ (i+1:ℕ)*t → d.checkedAt b s (onSlice d.M L U check) i x t = true) :
    d.checkedAt b s (onSlice d.M L U check) i x t = true := by
  by_cases ha : inRange d.M (d.cap b s) d.N i x t = true
  · by_cases hb : L*t ≤ x*d.M ∧ x*d.M ≤ U*t
    · obtain ⟨_,hc,hi⟩ := of_decide_eq_true ha
      apply h _ hb.1 _ hi
      · have hz : ((L:ℤ)*d.N)*t ≤ (((i+1:ℕ):ℤ)*d.M)*t := by
          calc
            _ = (L*t)*d.N := by ring
            _ ≤ (x*d.M)*d.N := mul_le_mul_of_nonneg_right hb.1 (Int.natCast_nonneg _)
            _ = (x*d.N)*d.M := by ring
            _ ≤ ((i+1:ℕ)*t)*d.M := mul_le_mul_of_nonneg_right hi (Int.natCast_nonneg _)
            _ = _ := by ring
        exact_mod_cast le_of_mul_le_mul_right hz ht
      · rcases min_choice U (d.cap b s) with e|e
        · rw [e]; exact hb.2
        · rw [e]; exact hc
    · simp [checkedAt,onSlice,ha,hb]
  · simp [checkedAt,ha]

/-- Every activation test omitted by the shorter loops lies outside
the allowed slice, outside the source domain or outside the cap. -/
theorem Data.enumerateSlice_full (d : Data) (L U b : ℕ) (s : Bool)
    (check : ℕ → ℤ → ℤ → Bool)
    (hN : 0 < d.N) (hM : 0 < d.M) (hW : 0 < d.W) (hC : 0 < d.C) (hμ : 0 < d.μ)
    (hle : L ≤ min U (d.cap b s)) (he : d.enumerateSlice L U b s check = true) :
    d.enumerate b s (onSlice d.M L U check) = true := by
  rw [enumerateSlice,ite_eq_left hle] at he
  apply List.all_eq_true.mpr
  intro i hi
  have hh := List.all_eq_true.mp he i hi
  simp only [enumerateAt,Bool.and_eq_true]
  refine ⟨⟨?_,List.all_eq_true.mpr ?_⟩,List.all_eq_true.mpr ?_⟩
  · apply d.restrict_check _ _ _ _ _ _ _ _ (Int.natCast_pos.mpr hN)
    intro hg _ _ _
    simp only [enumerateSliceAt,hg,ite_true,Bool.and_eq_true] at hh
    exact hh.1.1
  · intro m _
    apply d.restrict_check _ _ _ _ _ _ _ _ (Int.natCast_pos.mpr hM)
    intro hg hl hh' ht
    simp only [enumerateSliceAt,hg,ite_true,Bool.and_eq_true] at hh
    have hm := Int.natCast_pos.mpr hM
    have hl' : L ≤ m := by exact_mod_cast le_of_mul_le_mul_right hl hm
    have hu : m ≤ min U (d.cap b s) := by exact_mod_cast le_of_mul_le_mul_right hh' hm
    have hv : m ≤ (i+1)*d.M/d.N := (Nat.le_div_iff_mul_le hN).mpr (by exact_mod_cast ht)
    have hpass := List.all_eq_true.mp hh.1.2 m (mem_between hl' (le_min hu hv))
    simp only [checkedAt,onSlice,hpass,ite_self]
  · intro k hk
    apply d.restrict_check _ _ _ _ _ _ _ _ (mul_pos (Int.natCast_pos.mpr hW) hμ)
    intro hg hl hu _
    simp only [enumerateSliceAt,hg,ite_true,Bool.and_eq_true] at hh
    exact List.all_eq_true.mp hh.2 k
      (mem_envelopeRange hM hC (Nat.lt_succ_iff.mp (List.mem_range.mp hk)) hl hu)

private theorem onSlice_spec {M L U : ℕ} {check : ℕ → ℤ → ℤ → Bool}
    {i : ℕ} {x t : ℤ} (hm : 0 < M) (ht : 0 < t)
    (hlo : (L:ℝ)/M ≤ (x:ℝ)/t) (hhi : (x:ℝ)/t ≤ (U:ℝ)/M)
    (he : onSlice M L U check i x t = true) : check i x t = true := by
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have h : (L:ℤ)*t ≤ x*M ∧ x*M ≤ (U:ℤ)*t := by
    constructor
    · exact_mod_cast (div_le_div_iff₀ hm' ht').mp hlo
    · exact_mod_cast (div_le_div_iff₀ ht' hm').mp hhi
  rwa [onSlice,ite_eq_left h] at he

private theorem grid_knot {M W i : ℕ} {b μ l : ℝ} (hm : 0 < M) (hi : (i:ℝ)/M ≤ 1) :
    TestKnot M W b μ l ((i:ℝ)/M) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hm : (0:ℝ) < M), one_mul] at hi
  exact .inr (.inr (.inl ⟨i,Nat.cast_le.mp hi,rfl⟩))

theorem Data.enumerate_sliceGrid (d : Data) (L U b : ℕ) (s : Bool) (check : ℕ → ℤ → ℤ → Bool)
    (hN : 0 < d.N) (hM : 0 < d.M) (hW : 0 < d.W) (hC : 0 < d.C) (hμ : 0 < d.μ)
    (hu : ∀ i, i ≤ d.N → entry d.C d.y i ≤ 1)
    (sound : ∀ i j : ℕ, i < j → j ≤ d.N → ∀ x t : ℤ, 0 < t → 0 ≤ x → x ≤ t →
      check i x t = true →
      entry d.C d.y i - entry d.C d.y j ≤
        ((j:ℝ)-(i:ℝ))/d.N * interpolate d.W d.C (d.env b s)
          (max (entry d.C d.y (i+1) - ((d.μ : ℝ)/d.C)*((x:ℝ)/t)) 0) +
        min (((d.μ : ℝ)/d.C) * (((j:ℝ)-(i:ℝ))/d.N)) (interpolate d.M d.C (d.pay b s) ((x:ℝ)/t)))
    (he : d.enumerateSlice L U b s check = true) : d.sliceGrid L U b s := by
  intro i j hij hj q hq hqi
  have hi := lt_of_lt_of_le hij hj
  let l := min ((d.cap b s : ℝ)/d.M) (((i+1:ℕ):ℝ)/d.N)
  let a := (L:ℝ)/d.M
  let c := min ((U:ℝ)/d.M) l
  have hl : l ≤ 1 :=
    (min_le_right _ _).trans ((div_le_iff₀ (Nat.cast_pos.mpr hN : (0:ℝ) < d.N)).mpr
      (by rw [one_mul]; exact Nat.cast_le.mpr hi))
  have hm : 0 < (d.μ : ℝ)/d.C := div_pos (Int.cast_pos.mpr hμ) (Nat.cast_pos.mpr hC)
  have he' : d.enumerate b s (onSlice d.M L U check) = true := by
    have hu' := hq.1.trans hq.2
    rw [div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hM : (0:ℝ) < d.M)] at hu'
    have hle : L ≤ min U (d.cap b s) := Nat.cast_le.mp hu'
    exact d.enumerateSlice_full L U b s check hN hM hW hC hμ hle he
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hcl : c ≤ l := min_le_right _ _
  have hqc : q ≤ c := by
    have hq' := hq.2
    rw [Nat.cast_min, ← min_div_div_right (Nat.cast_nonneg _)] at hq'
    exact le_min (le_min_iff.mp hq').1 (le_min (le_min_iff.mp hq').2 hqi)
  refine of_knots_between hM hW hm (hu (i+1) hi) hl (interp_affine hM d.C (d.pay b s))
    (interp_affine hW d.C (d.env b s)) ha hcl
    (grid_knot hM (hq.1.trans (hqc.trans (hcl.trans hl)))) ?_ ?_ hq.1 hqc
  · rcases min_choice ((U:ℝ)/d.M) l with hc|hc
    · have h1 := hcl.trans hl
      rw [show c = (U:ℝ)/d.M from hc] at h1 ⊢
      exact grid_knot hM h1
    · exact .inr (.inl hc)
  · intro z hz hzc hk
    obtain ⟨x,t,ht,hx,hxt,hc,rfl⟩ :=
      d.enumerate_knot b s _ hN hM hW hC hμ he' hi (ha.trans hz) (hzc.trans hcl) hk
    exact sound i j hij hj x t ht hx hxt
      (onSlice_spec hM ht hz (hzc.trans (min_le_left _ _)) hc)

#print axioms Data.enumerate_sliceGrid
end WTAP.BinaryEnvelope
