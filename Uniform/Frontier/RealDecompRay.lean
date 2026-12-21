module

public import Uniform.Frontier.RealDecompQuery

@[expose] public section

/-! Exact ray shooting. Given an integral atom u on the smallest current
face, bisect the ray x − λu on a grid of spacing 1/M². Any constraint
violated at the first infeasible grid point attains the true minimum
ratio. This follows by an integer cross-product argument. -/
namespace WTAP.Time.Decomp
open Finset Local Local.Separation
variable {L E : Type} [Fintype L] [Fintype E] [DecidableEq E]

noncomputable def rank (P : L → Finset E) (x : Data L) := Module.finrank ℝ (tight P (real x))

variable {P : L → Finset E} {O : Oracles L E} {x : Data L}

omit [Fintype E] in
theorem rank_bound (P : L → Finset E) (x : Data L) : rank P x ≤ dim L := by
  simpa only [rank,dim,Vec,Module.finrank_pi,Fintype.card_option] using (tight P (real x)).finrank_le

omit [Fintype E] in
theorem rank_pos (P : L → Finset E) (x : Data L) (h : 0 < x none) : 0 < rank P x := by
  by_contra! hh
  have he : tight P (real x) = ⊥ := by
    refine (Submodule.eq_of_le_of_finrank_le bot_le ?_).symm
    exact hh.trans (Nat.zero_le _)
  have hz : real x ∈ tight P (real x) := fun _ h => h
  rw [he,Submodule.mem_bot] at hz
  have h0 := congrFun hz none
  simp [real] at h0
  omega

omit [Fintype E] in
theorem cone_int {v : Data L} : Cone P (real v) ↔ ∀ r, 0 ≤ evalZ P v r := by
  unfold Cone
  simp only [← cast_eval]
  exact forall_congr' fun r => by norm_cast

omit [Fintype E] in
theorem data_bounds (hx : Cone P (real x)) (i : Option L) : 0 ≤ x i ∧ x i ≤ x none := by
  have h : (0 : ℝ) ≤ x i := hx.nonneg i
  exact ⟨by exact_mod_cast h, Int.cast_le.mp (hx.le i)⟩

theorem snapped {k M z w a b : ℤ} (hb : 0 ≤ b) (hbM : b ≤ M) (hwM : w ≤ M)
    (hw : 0 ≤ w) (hl : 0 ≤ M^2 * z - k*w) (hh : M^2 * a - (k+1)*b < 0) :
    0 ≤ b*z - a*w := by
  have hM : 0 ≤ M := hb.trans hbM
  have g : M^2*a + 1 ≤ (k+1)*b := by omega
  by_contra! hn
  have t : b*z+1 ≤ a*w := by omega
  have e : w ≠ 0 := by
    intro he
    rw [he,mul_zero,sub_zero] at hl hn
    by_cases hz : 0 ≤ z
    · exact (not_lt.mpr (mul_nonneg hb hz)) hn
    have hz' : z < 0 := lt_of_not_ge hz
    have hm : 0 < M := by
      by_contra! hn'
      have hmb : b = 0 := by omega
      simp [hmb] at hn
    exact (not_lt.mpr hl) (mul_neg_of_pos_of_neg (sq_pos_of_pos hm) hz')
  have hf : b*w ≤ M^2 := by rw [sq]; exact mul_le_mul hbM hwM hw hM
  have hw' := lt_of_le_of_ne hw (Ne.symm e)
  nlinarith only [mul_nonneg hb hl, mul_le_mul_of_nonneg_right g hw,
    mul_le_mul_of_nonneg_left t (sq_nonneg M),hf,hw']

section
variable [DecidableEq L]

def probe (S : Finset L) (x : Data L) (E : Type) [Fintype E] (k : ℕ) :=
  next x (atom S) ((mulCap L E : ℤ)^2) k

def test (O : Oracles L E) (x : Data L) (S : Finset L) (k : ℕ) :=
  (O.sep (probe S x E k)).isNone

def high (x : Data L) (E : Type) [Fintype E] := (mulCap L E)^2 * (x none).toNat + 1

structure Extract (L : Type) where
  S : Finset L
  a : ℤ
  b : ℤ
  asks : ℕ
  tests : ℕ

def Extract.rest (e : Extract L) (x : Data L) : Data L := next x (atom e.S) e.b e.a

/-- All arithmetic in the algorithm is integral. The fuel f is a bit bound
on the initial search interval. The list ls gives each label exactly once. -/
def take (P : L → Finset E) (O : Oracles L E) (ls : List L) (f : ℕ) (x : Data L) :
    Extract L :=
  let v := pick O x ls
  let c := bisect (test O x v.1) f 0 (high x E)
  let r := (O.sep (probe v.1 x E (c.1+1))).getD (total L E)
  ⟨v.1,evalZ P x r,evalZ P (atom v.1) r,v.2,c.2+1⟩

theorem test_zero (ho : Correct P O) (hx : Cone P (real x)) (S : Finset L) :
    test O x S 0 = true := by
  unfold test
  cases he : O.sep (probe S x E 0) with
  | none => rfl
  | some r =>
    exfalso
    have hv := ho.reject _ _ he
    rw [probe,real_next,map_sub,map_smul,map_smul] at hv
    simp only [Nat.cast_zero,Int.cast_zero,zero_mul,sub_zero,smul_eq_mul,Int.cast_pow] at hv
    exact (not_lt.mpr (mul_nonneg (sq_nonneg _) (hx r))) hv

theorem test_high (ho : Correct P O) (hx : Cone P (real x)) (S : Finset L) :
    test O x S (high x E) = false := by
  unfold test
  cases he : O.sep (probe S x E (high x E)) with
  | some r => rfl
  | none =>
    exfalso
    have hv := (data_bounds (ho.accept _ he) none).1
    simp only [probe,next,atom,mul_one,high,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,
      Int.natCast_one,Int.toNat_of_nonneg (data_bounds hx none).1] at hv
    omega

theorem test_pair (ho : Correct P O) (x : Data L) (S : Finset L) (k : ℕ)
    (h : test O x S k = true) (h' : test O x S (k+1) = false) :
    Cone P (real (probe S x E k)) ∧
    row P ((O.sep (probe S x E (k+1))).getD (total L E)) (real (probe S x E (k+1))) < 0 := by
  constructor
  · apply ho.accept
    exact Option.isNone_iff_eq_none.mp h
  · unfold test at h'
    cases he : O.sep (probe S x E (k+1)) with
    | none => simp [he] at h'
    | some r => exact ho.reject _ _ he

structure Good (P : L → Finset E) (x : Data L) (e : Extract L) : Prop where
  cover : ∀ t, Hits P e.S t
  a_pos : 0 < e.a
  b_pos : 0 < e.b
  b_cap : e.b ≤ mulCap L E
  a_cap : e.a ≤ e.b * x none
  valid : Cone P (real (e.rest x))
  drop : rank P (e.rest x) < rank P x

theorem exact_step (hx : Cone P (real x)) {S : Finset L} (hs : Face P x (point S))
    (hc : ∀ t, Hits P S t) {k : ℕ} (hl : Cone P (real (probe S x E k)))
    {r : Row L E} (hh : row P r (real (probe S x E (k+1))) < 0) (asks tests : ℕ) :
    Good P x ⟨S,evalZ P x r,evalZ P (atom S) r,asks,tests⟩ := by
  let v := atom S
  let M := (mulCap L E : ℤ)
  let a := evalZ P x r
  let b := evalZ P v r
  have hv : Cone P (real v) := by unfold v; rw [real_atom]; exact hs.2.1
  have hw (q : Row L E) : evalZ P v q ≤ M := by
    have h := point_bound P S q
    rw [← real_atom,← cast_eval] at h
    exact_mod_cast h
  have ha : 0 ≤ a := cone_int.mp hx _
  have hb : 0 ≤ b := cone_int.mp hv _
  have hlt : M^2*a - ((k:ℤ)+1)*b < 0 := by
    rw [← cast_eval,probe,evalZ_next,Int.cast_lt_zero] at hh
    simpa [a,b,v,M] using hh
  have hb' : 0 < b := by
    by_contra! hn
    rw [le_antisymm hn hb,mul_zero,sub_zero] at hlt
    exact (not_lt.mpr (mul_nonneg (sq_nonneg _) ha)) hlt
  have ht (q : Row L E) (hq : evalZ P x q = 0) : evalZ P v q = 0 := by
    have hp : row P q (real x) = 0 := by rw [← cast_eval,hq,Int.cast_zero]
    have h := tight_of_face hs q hp
    rw [← real_atom,← cast_eval,Int.cast_eq_zero] at h
    exact h
  have ha' : 0 < a := by
    by_contra! hn
    exact hb'.ne' (ht r (le_antisymm hn ha))
  have valid : Cone P (real (next x v b a)) := by
    apply cone_int.mpr
    intro q
    rw [evalZ_next]
    have hq := cone_int.mp hl q
    rw [probe,evalZ_next] at hq
    exact snapped hb (hw r) (hw q) (cone_int.mp hv q) hq hlt
  have hn := (data_bounds valid none).1
  have hvn : v none = 1 := rfl
  simp only [next,hvn,mul_one] at hn
  refine ⟨hc,ha',hb',hw r,sub_nonneg.mp hn,valid,?_⟩
  let y := next x v b a
  change rank P y < rank P x
  have sub : tight P (real y) ≤ tight P (real x) := by
    intro z hz q hq
    rw [← cast_eval,Int.cast_eq_zero] at hq
    exact hz q (by rw [← cast_eval,Int.cast_eq_zero,show y = next x v b a from rfl,
      evalZ_next,hq,ht q hq,mul_zero,mul_zero,sub_zero])
  by_contra! hle
  have eq := Submodule.eq_of_le_of_finrank_le sub hle
  have hr : row P r (real y) = 0 := by
    rw [← cast_eval,Int.cast_eq_zero,show y = next x v b a from rfl,evalZ_next]
    exact sub_eq_zero.mpr (mul_comm b a)
  have hm : real x ∈ tight P (real y) := by rw [eq]; exact fun _ h => h
  have h := hm r hr
  rw [← cast_eval, Int.cast_eq_zero] at h
  exact ha'.ne' h

theorem take_spec (hi : OddIntegral P) (ho : Correct P O) (hx : Cone P (real x))
    (h : 0 < x none) (ls : List L) (hl : ∀ l, l ∈ ls) {f : ℕ} (hf : high x E ≤ 2^f) :
    let e := take P O ls f x
    Good P x e ∧ e.asks = ls.length ∧ e.tests = f+1 := by
  obtain ⟨hcnt,hs,hcov⟩ := pick_spec hi ho hx h ls hl
  have hp : 0 < high x E := Nat.succ_pos _
  obtain ⟨_,_,hlo,hhi,hf'⟩ := bisect_spec _ f 0 (high x E) (test_zero ho hx _)
    (test_high ho hx (pick O x ls).1) hp (by simpa using hf)
  obtain ⟨hl',hh⟩ := test_pair ho _ _ _ hlo hhi
  exact ⟨exact_step hx hs hcov hl' hh _ _,hcnt,congrArg (· + 1) hf'⟩

end

end WTAP.Time.Decomp

#print axioms WTAP.Time.Decomp.exact_step
#print axioms WTAP.Time.Decomp.take_spec
