module

public import Uniform.Frontier.RealDecompDirection

@[expose] public section

/-! Locating a vertex using only separation, first part.

While constructing the active set, it would be incorrect to take an
arbitrary direction on the known tight rows and simply move to the
opposite face. Another tight row might be lost. Two short probes detect
precisely this obstruction, adding a new row without a move when either
probe is outside the polytope. -/
namespace WTAP.Time.Decomp
open Finset Local Local.Separation WTAP.Frontier.Active
variable {K : KernelBound}

abbrev Sep (L E : Type) := Data L → Option (Row L E)

variable {L E : Type} [Fintype L] [Fintype E] [DecidableEq E]

structure IsSep (P : L → Finset E) (s : Sep L E) : Prop where
  accept : ∀ x, s x = none → Cone P (real x)
  reject : ∀ x r, s x = some r → evalZ P x r < 0

def capD (K : KernelBound) (L E : Type) [Fintype L] [Fintype E] := mulCap L E * mag K L E
def topD (K : KernelBound) (x : Data L) (E : Type) [Fintype E] := (capD K L E)^2 * (x none).toNat + 1
def checkD (K : KernelBound) (s : Sep L E) (x v : Data L) (k : ℕ) :=
  (s (next x v ((capD K L E:ℤ)^2) k)).isNone

variable {P : L → Finset E} {s : Sep L E} {x v : Data L} {R : List (Row L E)}
  {f : ℕ}

omit [DecidableEq E] in
theorem capD_pos : 0 < capD K L E :=
  Nat.mul_pos mulCap_pos (Nat.pow_pos (Nat.succ_pos _))

omit [DecidableEq E] in
theorem mag_le : mag K L E ≤ capD K L E := by
  exact Nat.le_mul_of_pos_left _ mulCap_pos

theorem Direction.limit (hv : Direction K P R v) (q : Row L E) :
    (evalZ P v q).natAbs ≤ capD K L E := by
  have hh (g : L → ℤ) (h : ∀ l, (g l).natAbs ≤ (Fintype.card E+1)*mag K L E) :
      (∑ l, g l).natAbs ≤ capD K L E := by
    refine le_trans (Int.natAbs_sum_le _ _) ?_
    have he := sum_le_card_nsmul univ (fun l => (g l).natAbs) _
      (fun l _ => h l)
    rw [card_univ,smul_eq_mul] at he
    unfold capD mulCap
    rw [Nat.add_mul,one_mul,mul_assoc]
    exact he.trans (Nat.le_add_left _ _)
  rcases q with i|l|e|B
  · exact (hv.size _).trans mag_le
  · rw [evalZ,hv.mass,zero_sub,Int.natAbs_neg]
    exact (hv.size _).trans mag_le
  · rw [evalZ,hv.mass,sub_zero]
    apply hh
    intro l
    split
    · exact (hv.size _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    · exact Nat.zero_le _
  · rw [evalZ,hv.mass,mul_zero,sub_zero]
    apply hh
    intro l
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul ((coeff_bound P _ l).trans (Nat.succ_le_succ (card_le_univ _))) (hv.size _)

theorem checkD_zero (hs : IsSep P s) (hx : Cone P (real x)) (v : Data L) :
    checkD K s x v 0 = true := by
  unfold checkD
  cases hr : s _ with
  | none => rfl
  | some r =>
    exfalso
    have h := hs.reject _ _ hr
    rw [evalZ_next,Nat.cast_zero,zero_mul,sub_zero] at h
    exact (not_lt.mpr (mul_nonneg (sq_nonneg _) (cone_int.mp hx r))) h

theorem checkD_top (hs : IsSep P s) (hx : Cone P (real x)) (hv : Direction K P R v) :
    checkD K s x v (topD K x E) = false := by
  unfold checkD
  cases hr : s _ with
  | some _ => rfl
  | none =>
    exfalso
    obtain ⟨l,hl⟩ := hv.nonzero
    have ht := data_bounds (hs.accept _ hr) (some l)
    have h0 := data_bounds hx (some l)
    have h1 := (data_bounds hx none).1
    let B := (capD K L E:ℤ)^2
    have hB : 0 ≤ B := sq_nonneg _
    have hi : (topD K x E:ℤ) = B*x none+1 := by
      simp [topD,B,Int.toNat_of_nonneg h1]
    simp only [next,hv.mass,mul_zero,sub_zero,hi] at ht
    change 0 ≤ B*x (some l) - _ ∧ B*x (some l) - _ ≤ B*x none at ht
    have hw : 0 ≤ B*x none+1 := by positivity
    rcases lt_or_gt_of_ne hl with hneg|hpos
    · have h' := mul_le_mul_of_nonneg_left (show v (some l) ≤ -1 by omega) hw
      have := mul_nonneg hB h0.1
      rw [mul_neg_one] at h'
      omega
    · have h' := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ v (some l) by omega) hw
      have := mul_le_mul_of_nonneg_left h0.2 hB
      rw [mul_one] at h'
      omega

structure Move (L E : Type) where
  y : Data L
  r : Row L E
  count : ℕ

structure Advance (K : KernelBound) (P : L → Finset E) (x v : Data L) (f : ℕ) (m : Move L E) : Prop where
  feasible : Cone P (real m.y)
  pos : 0 < m.y none
  cap : m.y none ≤ (capD K L E:ℤ) * x none
  keep : ∀ q, evalZ P x q = 0 → evalZ P m.y q = 0
  active : evalZ P m.y m.r = 0
  cuts : evalZ P v m.r ≠ 0
  calls : m.count ≤ f+3

def shoot (K : KernelBound) (P : L → Finset E) (s : Sep L E) (x v : Data L) (f : ℕ) : Move L E :=
  let c := bisect (checkD K s x v) f 0 (topD K x E)
  let r := (s (next x v ((capD K L E:ℤ)^2) (c.1+1:ℕ))).getD (total L E)
  ⟨next x v (evalZ P v r) (evalZ P x r),r,c.2+3⟩

def hop (K : KernelBound) (P : L → Finset E) (s : Sep L E) (x v : Data L) (f : ℕ) : Move L E :=
  match s (next x v (capD K L E) 1) with
  | some r => ⟨x,r,1⟩
  | none =>
    match s (next x v (capD K L E) (-1)) with
    | some r => ⟨x,r,2⟩
    | none => shoot K P s x v f

theorem blocked (hx : Cone P (real x)) (hp : 0 < x none) (hv : Direction K P R v)
    {r : Row L E} {i : ℕ} (hi : i ≤ f+3)
    (hr : evalZ P (next x v (capD K L E) 1) r < 0 ∨
       evalZ P (next x v (capD K L E) (-1)) r < 0) : Advance K P x v f ⟨x,r,i⟩ := by
  have h := cone_int.mp hx r
  have hM : (1:ℤ) ≤ capD K L E := by exact_mod_cast (show 1 ≤ capD K L E from capD_pos)
  have hk := hv.limit r
  simp only [evalZ_next,one_mul,neg_mul] at hr
  have ha : evalZ P x r = 0 := by
    by_contra hn
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ evalZ P x r by omega)
      (Int.natCast_nonneg (capD K L E))
    rw [mul_one] at hh
    omega
  have hb : evalZ P v r ≠ 0 := by rw [ha,mul_zero] at hr; omega
  exact ⟨hx,hp,le_mul_of_one_le_left hp.le hM,fun _ h => h,ha,hb,hi⟩

theorem shoot_spec (hs : IsSep P s) (hx : Cone P (real x)) (hp : 0 < x none)
    (hv : Direction K P R v) (hf : topD K x E ≤ 2^f)
    (hkeep : ∀ q, evalZ P x q = 0 → evalZ P v q = 0) :
    Advance K P x v f (shoot K P s x v f) := by
  let c := bisect (checkD K s x v) f 0 (topD K x E)
  let M := (capD K L E:ℤ)
  let r := (s (next x v (M^2) (c.1+1:ℕ))).getD (total L E)
  let a := evalZ P x r
  let b := evalZ P v r
  have hc : checkD K s x v c.1 = true ∧ checkD K s x v (c.1+1) = false ∧ c.2 = f :=
    (bisect_spec _ f 0 _ (checkD_zero hs hx v) (checkD_top hs hx hv)
      (Nat.succ_pos _) (by simpa using hf)).2.2
  have hl := hs.accept _ (Option.isNone_iff_eq_none.mp hc.1)
  have hh : M^2*a - ((c.1:ℤ)+1)*b < 0 := by
    have ht : s (next x v (M^2) (c.1+1:ℕ)) = some r := by
      have h := hc.2.1
      change (s (next x v (M^2) (c.1+1:ℕ))).isNone = false at h
      unfold r
      cases he : s _ with
      | none => rw [he] at h; contradiction
      | some _ => rfl
    have ht' := hs.reject _ _ ht
    rwa [evalZ_next,Int.natCast_add,Int.natCast_one] at ht'
  have ha : 0 ≤ a := cone_int.mp hx _
  have hb : 0 < b := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (c.1:ℤ)+1 by positivity) h
    exact (not_lt.mpr (sub_nonneg.mpr (hn.trans (mul_nonneg (sq_nonneg _) ha)))) hh
  have hb' : b ≤ M := by have := hv.limit r; unfold b M; omega
  refine ⟨?_,?_,?_,?_,?_,hb.ne',Nat.add_le_add_right hc.2.2.le _⟩
  · apply cone_int.mpr
    intro q
    change 0 ≤ evalZ P (next x v b a) q
    rw [evalZ_next]
    have hn := cone_int.mp hl q
    rw [evalZ_next] at hn
    have hz := cone_int.mp hx q
    rcases le_total (evalZ P v q) 0 with h|h
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos ha h).trans (mul_nonneg hb.le hz))
    · have hq : evalZ P v q ≤ M := by have := hv.limit q; unfold M; omega
      exact snapped hb.le hb' hq h hn hh
  · change 0 < b*x none - a*v none
    rw [hv.mass,mul_zero,sub_zero]
    exact mul_pos hb hp
  · change b*x none - a*v none ≤ M*x none
    rw [hv.mass,mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_right hb' hp.le
  · intro q hq
    change evalZ P (next x v b a) q = 0
    rw [evalZ_next,hq,hkeep q hq,mul_zero,mul_zero,sub_zero]
  · change evalZ P (next x v b a) r = 0
    rw [evalZ_next]
    exact sub_eq_zero.mpr (mul_comm b a)

theorem hop_spec (hs : IsSep P s) (hx : Cone P (real x)) (hp : 0 < x none)
    (hv : Direction K P R v) (hf : topD K x E ≤ 2^f) :
    Advance K P x v f (hop K P s x v f) := by
  unfold hop
  cases h₁ : s (next x v (capD K L E) 1) with
  | some r => exact blocked hx hp hv (by omega) (.inl (hs.reject _ _ h₁))
  | none =>
    cases h₂ : s (next x v (capD K L E) (-1)) with
    | some r => exact blocked hx hp hv (by omega) (.inr (hs.reject _ _ h₂))
    | none =>
      apply shoot_spec hs hx hp hv hf
      intro q hq
      have h := cone_int.mp (hs.accept _ h₁) q
      have h' := cone_int.mp (hs.accept _ h₂) q
      simp only [evalZ_next,hq,mul_zero,one_mul,neg_mul] at h h'
      omega

end WTAP.Time.Decomp

#print axioms WTAP.Time.Decomp.hop_spec
