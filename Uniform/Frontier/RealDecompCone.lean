module

public import Uniform.Frontier.RealDecompRows
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
The local cover LP in homogeneous coordinates. Coordinate none is the
remaining total mass. A coordinate some l is the remaining mass of link l.
Rows are specified for proofs but the algorithm does not enumerate them.
-/
namespace WTAP.Time.Decomp
open Finset Local Local.Separation
open scoped Classical
variable {L E : Type} [Fintype L] [Fintype E] [DecidableEq E]

abbrev Vec (L : Type) := Option L → ℝ
abbrev Data (L : Type) := Option L → ℤ

def atom [DecidableEq L] (S : Finset L) : Data L
  | none => 1
  | some l => if l ∈ S then 1 else 0

def real (x : Data L) : Vec L := fun i => x i
def dim (L : Type) [Fintype L] := Fintype.card L + 1
def mulCap (L E : Type) [Fintype L] [Fintype E] :=
  1 + Fintype.card L * (Fintype.card E + 1)

noncomputable section

def point (S : Finset L) : Vec L
  | none => 1
  | some l => bit (l ∈ S)

omit [Fintype L] in
theorem real_atom [DecidableEq L] (S : Finset L) : real (atom S) = point S := by
  ext i
  cases i with
  | none => simp [real,atom,point]
  | some l => by_cases h : l ∈ S <;> simp [real,atom,point,h]

abbrev Row (L E : Type) := Option L ⊕ L ⊕ E ⊕ {B : Finset E // Odd B.card}

def total (L E : Type) : Row L E := .inl none

variable (P : L → Finset E)

def value (x : Vec L) : Row L E → ℝ
  | .inl i => x i
  | .inr (.inl l) => x none - x (some l)
  | .inr (.inr (.inl e)) => Local.load P (x ∘ some) e - x none
  | .inr (.inr (.inr B)) =>
      (∑ l, (coeff P B.val l : ℝ) * x (some l)) - (B.val.card + 1) * x none

def row (r : Row L E) : Vec L →ₗ[ℝ] ℝ where
  toFun x := value P x r
  map_add' x y := by
    rcases r with i|l|e|B
    · simp [value]
    · simp [value]; ring
    · simp only [value,Local.load,Function.comp_apply,Pi.add_apply,ite_add_zero,
        sum_add_distrib]
      ring
    · simp only [value,Pi.add_apply,mul_add,sum_add_distrib]
      ring
  map_smul' t x := by
    rcases r with i|l|e|B
    · simp [value]
    · simp [value,mul_sub]
    · simp only [value,Local.load,Function.comp_apply,Pi.smul_apply,smul_eq_mul,
        mul_sub,mul_sum,mul_ite,mul_zero,RingHom.id_apply]
    · simp only [value,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
        mul_sub,mul_sum,mul_left_comm]

omit [Fintype E] in
theorem row_apply (r : Row L E) (x : Vec L) : row P r x = value P x r := rfl

omit [Fintype E] in
theorem integral (x : Data L) (r : Row L E) :
    ∃ z : ℤ, row P r (real x) = z := by
  rcases r with i|l|e|B
  · exact ⟨x i, rfl⟩
  · exact ⟨x none - x (some l),by simp [row_apply,value,real]⟩
  · exact ⟨(∑ l, if e ∈ P l then x (some l) else 0) - x none,by
      simp [row_apply,real,value,Local.load]⟩
  · exact ⟨(∑ l, (coeff P B.val l : ℤ) * x (some l)) - (B.val.card + 1) * x none,
      by simp [row_apply,real,value]⟩

theorem point_bound (S : Finset L) (r : Row L E) :
    row P r (point S) ≤ (mulCap L E : ℝ) := by
  let m := (Fintype.card E : ℝ) + 1
  have hm : 1 ≤ m := by unfold m; simp
  have h1 : (1:ℝ) ≤ mulCap L E := by unfold mulCap; norm_cast; omega
  have b (f : L → ℝ) (h : ∀ l, f l ≤ m) : ∑ l, f l ≤ (mulCap L E : ℝ) := by
    have hh := sum_le_card_nsmul univ f m (fun l _ => h l)
    rw [card_univ,nsmul_eq_mul] at hh
    unfold mulCap
    push_cast
    exact hh.trans (le_add_of_nonneg_left zero_le_one)
  rcases r with i|l|e|B
  · cases i
    · exact h1
    · exact (bit_le_one _).trans h1
  · exact (sub_le_self 1 (bit_nonneg _)).trans h1
  · refine (sub_le_self _ zero_le_one).trans (b _ ?_)
    intro l
    by_cases h : e ∈ P l
    · exact (ite_eq_left h).le.trans ((bit_le_one _).trans hm)
    · exact (ite_eq_right h).le.trans (zero_le_one.trans hm)
  · simp only [row_apply,value,point,mul_one]
    refine (sub_le_self _ (by positivity)).trans (b _ ?_)
    intro l
    refine (mul_le_of_le_one_right (Nat.cast_nonneg _) (bit_le_one _)).trans ?_
    have hh := (coeff_bound P B.val l).trans (Nat.add_le_add_right (card_le_univ B.val) 1)
    unfold m
    exact_mod_cast hh

def Cone (x : Vec L) := ∀ r : Row L E, 0 ≤ row P r x

variable {P}

omit [Fintype E] in
theorem Cone.nonneg {x : Vec L} (h : Cone P x) (i : Option L) : 0 ≤ x i :=
  h (.inl i)

omit [Fintype E] in
theorem Cone.le {x : Vec L} (h : Cone P x) (i : Option L) : x i ≤ x none := by
  cases i with
  | none => exact le_rfl
  | some l => exact sub_nonneg.mp (h (.inr (.inl l)))

omit [Fintype E] in
theorem Cone.smul {x : Vec L} (h : Cone P x) {a : ℝ} (ha : 0 ≤ a) : Cone P (a • x) := by
  intro r
  rw [map_smul,smul_eq_mul]
  exact mul_nonneg ha (h r)

omit [Fintype E] in
theorem cone_one (hi : OddIntegral P) {x : Vec L} (h : x none = 1) :
    Cone P x ↔ InHull P (x ∘ some) := by
  rw [show InHull P (x ∘ some) ↔ _ from (box_iff hi _).symm]
  constructor
  · intro hx
    refine ⟨⟨fun l => hx.nonneg _,fun e => ?_,fun B hB => ?_⟩,fun l => (hx.le _).trans_eq h⟩
    · exact h.ge.trans (sub_nonneg.mp (hx (.inr (.inr (.inl e)))))
    · change 1 ≤ rowValue P (x ∘ some) B
      rw [row_linear]
      have hh := hx (.inr (.inr (.inr ⟨B,hB⟩)))
      simp only [row_apply,value,h,mul_one] at hh
      simp only [Function.comp_apply]
      linarith
  · rintro ⟨hx,hb⟩ r
    rcases r with ( _ | l )|l|e|B
    · exact zero_le_one.trans_eq h.symm
    · exact hx.nonneg _
    · exact sub_nonneg.mpr ((hb l).trans_eq h.symm)
    · exact sub_nonneg.mpr (h.le.trans (hx.cover e))
    · have hh : 1 ≤ rowValue P (x ∘ some) B.val := hx.odd _ B.property
      rw [row_linear] at hh
      simp only [Function.comp_apply] at hh
      simp only [row_apply,value,h,mul_one]
      linarith


/-- The probability vectors in the current face are described using two
copies of the homogeneous LP and no enumeration of tight constraints. -/
def Face (P : L → Finset E) (x : Data L) (y : Vec L) : Prop :=
  y none = 1 ∧ Cone P y ∧
  Cone P ((mulCap L E : ℝ) • real x - y)

def tight (P : L → Finset E) (x : Vec L) : Submodule ℝ (Vec L) where
  carrier := {y | ∀ r, row P r x = 0 → row P r y = 0}
  add_mem' ha hb r hr := by rw [map_add,ha r hr,hb r hr,add_zero]
  zero_mem' _ _ := map_zero _
  smul_mem' a _ ha r hr := by rw [map_smul,ha r hr,smul_zero]

theorem tight_of_face {x : Data L} {y : Vec L} (h : Face P x y) :
    y ∈ tight P (real x) := by
  intro r hr
  have hh := h.2.2 r
  rw [map_sub,map_smul,hr,smul_zero] at hh
  exact le_antisymm (sub_nonneg.mp hh) (h.2.1 r)

theorem face_of_tight {x : Data L} (hx : Cone P (real x)) {S : Finset L}
    (hs : Cone P (point S)) (ht : point S ∈ tight P (real x)) : Face P x (point S) := by
  refine ⟨rfl,hs,fun r => ?_⟩
  rw [map_sub,map_smul,smul_eq_mul]
  by_cases hh : row P r (real x) = 0
  · rw [hh,ht r hh,mul_zero,sub_zero]
  obtain ⟨z,hz⟩ := integral P x r
  have h1 : (1:ℝ) ≤ row P r (real x) := by
    have hz' := lt_of_le_of_ne (hx r) (Ne.symm hh)
    rw [hz] at hz' ⊢
    exact_mod_cast (show (1:ℤ) ≤ z from Int.cast_pos.mp hz')
  exact sub_nonneg.mpr ((point_bound P S r).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) h1))

def Fix (q : List (L × Bool)) (y : Vec L) : Prop :=
  ∀ c ∈ q, y (some c.1) = if c.2 then 1 else 0

def Query (P : L → Finset E) (x : Data L) (q : List (L × Bool)) : Prop :=
  ∃ y, Face P x y ∧ Fix q y

/-- Each positive atom of a boxed representation inherits the tight
constraints of the old residual and the prescribed coordinate bits. -/
theorem query_integral (hi : OddIntegral P) {x : Data L} (hx : Cone P (real x))
    {q : List (L × Bool)} (hq : Query P x q) :
    ∃ S : Finset L, Face P x (point S) ∧ Fix q (point S) ∧ ∀ e, Hits P S e := by
  obtain ⟨y,hf,hfix⟩ := hq
  obtain ⟨D,hcov,hprob⟩ := (cone_one hi hf.1).mp hf.2.1
  have hm : y = ∑ i, D.mass i • point (D.out i) := by
    ext a
    rw [Finset.sum_apply]
    cases a with
    | none => simpa [point,hf.1] using D.total.symm
    | some l => exact (hprob l).symm
  have hc (i : D.ι) : Cone P (point (D.out i)) := by
    apply (cone_one hi rfl).mpr
    apply (box_iff hi _).mp
    exact ⟨cover_feasible (hcov i),fun _ => bit_le_one _⟩
  obtain ⟨i,hi'⟩ : ∃ i : D.ι, 0 < D.mass i := by
    by_contra! h
    have h0 := sum_nonpos (s := univ) (fun i _ => h i)
    rw [D.total] at h0
    exact not_le.mpr zero_lt_one h0
  have ht (r : Row L E) (hr : row P r y = 0) : row P r (point (D.out i)) = 0 := by
    rw [hm,map_sum] at hr
    simp only [map_smul,smul_eq_mul] at hr
    have hn (j : D.ι) (_ : j ∈ univ) := mul_nonneg (D.nonneg j) (hc j r)
    exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn).mp hr i (mem_univ i))).resolve_left hi'.ne'
  refine ⟨D.out i,face_of_tight hx (hc i) (fun r hr => ht r (tight_of_face hf r hr)),?_,hcov i⟩
  intro c hc'
  have h := hfix c hc'
  by_cases hh : c.2 = true
  · rw [ite_eq_left hh] at h ⊢
    exact (sub_eq_zero.mp (ht (.inr (.inl c.1)) (sub_eq_zero.mpr (hf.1.trans h.symm)))).symm
  · rw [ite_eq_right hh] at h ⊢
    exact ht (.inl (some c.1)) h

omit [DecidableEq E] in
theorem mulCap_pos : 0 < mulCap L E := by unfold mulCap; omega

theorem query_start {x : Data L} (hx : Cone P (real x)) (h : 0 < x none) :
    Query P x [] := by
  have h1 : (1:ℝ) ≤ real x none := by
    unfold real
    exact_mod_cast (show (1:ℤ) ≤ x none by omega)
  let t := (real x none)⁻¹
  have hp := zero_lt_one.trans_le h1
  refine ⟨t • real x,⟨?_,hx.smul (inv_nonneg.mpr hp.le),?_⟩,by simp [Fix]⟩
  · exact inv_mul_cancel₀ hp.ne'
  · rw [← sub_smul]
    apply hx.smul
    exact sub_nonneg.mpr ((inv_le_one_of_one_le₀ h1).trans
      (by exact_mod_cast (show 1 ≤ mulCap L E from mulCap_pos)))

end

end WTAP.Time.Decomp

#print axioms WTAP.Time.Decomp.query_integral
#print axioms WTAP.Time.Decomp.query_start
