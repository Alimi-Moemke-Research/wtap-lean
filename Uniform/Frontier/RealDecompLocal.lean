module

public import Mathlib.Algebra.BigOperators.Field
public import Uniform.Frontier.RealDecompRun
public import Uniform.Frontier.ScheduleGrid

@[expose] public section

namespace WTAP.Algorithm

/-- Only the length, normalization, and common denominator of each local
list are needed in this accounting. The bounds u and b depend only on
the original input size. -/
structure ChoiceList (L : Type) (u b : ℕ) where
  list : Local.Law (Finset L)
  length : Fintype.card list.ι ≤ u
  den : ℕ
  pos : 0 < den
  bits : den ≤ 2^b
  grid : ∀ i, Grid den (list.mass i)

end WTAP.Algorithm

/-! The integer solver supplies the required temporary-link choice.
All data of the distribution, including the weighted list and multiplier,
are returned by the solver. Real numbers appear only in its specification. -/
namespace WTAP.Time.Decomp
open Finset Local Local.Separation Algorithm

variable {L E : Type} [Fintype L] [Fintype E] [DecidableEq E] [DecidableEq L]
  {P : L → Finset E} {x : Data L} {k n f : ℕ} {r : Result L}

namespace Output

omit [Fintype E] [Fintype L] in
theorem weighted (r : Result L) (i : Option L) :
    (∑ j : Fin r.data.length, ((r.data[j.val].2:ℝ) * point r.data[j.val].1 i)) =
      (r.weight i : ℝ) := by
  have h := Fin.sum_univ_fun_getElem r.data (fun t => t.2 * atom t.1 i)
  unfold Result.weight
  rw [← h,Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul]
  exact congrArg ((r.data[j.val].2:ℝ) * ·) (congrFun (real_atom r.data[j.val].1) i).symm

def den (r : Result L) (x : Data L) := (r.factor * x none).toNat

omit [DecidableEq E] in
theorem scalar (hr : Output P x k n f r) (hp : 0 < x none) :
    0 < den r x ∧ ((den r x):ℤ) = r.factor * x none := by
  have h := mul_pos hr.scale.1 hp
  exact ⟨by unfold den; omega,Int.toNat_of_nonneg h.le⟩

noncomputable def law (hr : Output P x k n f r) (hp : 0 < x none) : Local.Law (Finset L) where
  ι := Fin r.data.length
  mass j := (r.data[j.val].2:ℝ) / den r x
  out j := r.data[j.val].1
  nonneg j := div_nonneg (by exact_mod_cast (hr.valid _ (List.getElem_mem ..)).1.le)
    (Nat.cast_nonneg _)
  total := by
    have h := weighted r none
    simp only [point,mul_one,hr.equation] at h
    rw [← sum_div,h,← (hr.scalar hp).2,Int.cast_natCast]
    exact div_self (Nat.cast_pos.mpr (hr.scalar hp).1).ne'

omit [DecidableEq E] in
theorem law_spec (hr : Output P x k n f r) (hp : 0 < x none) :
    (∀ i e, Hits P ((hr.law hp).out i) e) ∧
    (∀ l, (hr.law hp).prob (fun S => l ∈ S) = real x (some l) / real x none) ∧
    (∀ i, Grid (den r x) ((hr.law hp).mass i)) := by
  have hn : (den r x:ℝ) ≠ 0 := (Nat.cast_pos.mpr (hr.scalar hp).1).ne'
  refine ⟨fun i e => (hr.valid _ (List.getElem_mem ..)).2 e,?_,?_⟩
  · intro l
    have hh := weighted r (some l)
    simp only [point,hr.equation] at hh
    change (∑ i : Fin r.data.length, ((r.data[i.val].2:ℝ) / den r x) *
      bit (l ∈ r.data[i.val].1)) = _
    simp only [div_mul_eq_mul_div,← sum_div,hh]
    have hd := (hr.scalar hp).2
    have hd' : (den r x:ℝ) = r.factor * (x none:ℝ) := by exact_mod_cast hd
    rw [hd',Int.cast_mul]
    exact mul_div_mul_left _ _ (Int.cast_pos.mpr hr.scale.1).ne'
  · intro i
    exact ⟨r.data[i.val].2, mul_div_cancel₀ _ hn⟩

end Output

/-- Starting residual in units of one sixth of the input grid.
No overflow or truncation is used in the response formula. -/
def start (P : L → Finset E) (d : ℕ) (z : L → ℤ) : Data (L ⊕ E)
  | none => 6*d
  | some (.inl l) => min (6*d) (6*z l)
  | some (.inr e) =>
    let w := ∑ l, if e ∈ P l then z l else 0
    6*d - min (6*w) (min (2*d+3*w) (6*d))

omit [Fintype E] [DecidableEq L] in
theorem start_spec {d : ℕ} (hd : 0 < d) {y : L → ℝ} (hy : ∀ l, 0 ≤ y l)
    {z : L → ℤ} (hz : ∀ l, (z l : ℝ) = d * y l) (i : L ⊕ E) :
    real (start P d z) (some i) = 6 * (d:ℝ) * min 1 (complete P y i) := by
  have h : 0 < (d:ℝ) := by exact_mod_cast hd
  rcases i with l | e
  · simp only [complete,Sum.elim_inl,real,start,Int.cast_min,Int.cast_mul,
       Int.cast_natCast,Int.cast_ofNat,hz]
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 6*(d:ℝ)),mul_one,mul_assoc]
  · have hm : 1 - response (Local.load P y e) ≤ 1 :=
      sub_le_self _ (response_nonneg (sum_nonneg fun l _ => by split <;> simp [hy]))
    have he : ((∑ l, if e ∈ P l then z l else 0 : ℤ):ℝ) = d * Local.load P y e := by
      simp [Local.load,mul_sum,Int.cast_ite,hz,mul_ite]
    simp only [complete,Sum.elim_inr,min_eq_right hm,real,start,Int.cast_min,Int.cast_sub,
      Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Int.cast_add,he]
    unfold response
    rw [mul_sub,mul_one,mul_min_of_nonneg _ _ (by positivity : 0 ≤ 6*(d:ℝ)),
      mul_min_of_nonneg _ _ (by positivity : 0 ≤ 6*(d:ℝ)),mul_one]
    ring_nf

omit [DecidableEq L] in
theorem start_cone {d : ℕ} (hd : 0 < d) {y : L → ℝ} (hy : ∀ l, 0 ≤ y l)
    {z : L → ℤ} (hz : ∀ l, (z l : ℝ) = d * y l) (hi : OddIntegral (augment P)) :
    Cone (augment P) (real (start P d z)) := by
  let v : Vec (L ⊕ E) := fun j => match j with
    | none => 1
    | some i => min 1 (complete P y i)
  have hc : Cone (augment P) v :=
    (cone_one hi rfl).mpr (box_decomposition hi (complete_feasible P hy))
  have he : real (start P d z) = (6*(d:ℝ)) • v := by
    ext i
    cases i
    · simp [real,start,v]
    · exact start_spec hd hy hz _
  rw [he]
  exact hc.smul (by positivity)

def localList (P : L → Finset E) (O : Oracles (L ⊕ E) E) (ls : List (L ⊕ E))
    (d u b : ℕ) (z : L → ℤ) :=
  run (augment P) O ls (precision u (b+3)) (dim (L ⊕ E)) (start P d z)

/-- The length, common denominator and projection are exactly those of
the local-list interface in WTAP.Algorithm. The two query counters refer
to the same execution that supplies the returned probability law. -/
theorem localList_spec {d u b : ℕ} (hd : 0 < d) (hb : d ≤ 2^b)
    {y : L → ℝ} (hy : ∀ l, 0 ≤ y l)
    {z : L → ℤ} (hz : ∀ l, (z l : ℝ) = d * y l)
    (hi : OddIntegral (augment P)) {O : Oracles (L ⊕ E) E} (ho : Correct (augment P) O)
    (ls : List (L ⊕ E)) (hl : ∀ l, l ∈ ls) (hs : ls.length ≤ u)
    (hu : 1 + Fintype.card L + Fintype.card E ≤ u) :
    let R := localList P O ls d u b z
    R.asks ≤ u*u ∧ R.tests ≤ u*(precision u (b+3)+1) ∧
    ∃ K : ChoiceList L u (b+3+u*u),
      Fintype.card K.list.ι = R.data.length ∧ K.den = Output.den R (start P d z) ∧
      (∀ l, K.list.prob (fun S => l ∈ S) ≤ y l) ∧
      ∀ e, response (Local.load P y e) ≤ K.list.prob (fun S => Hits P S e) := by
  intro R
  let x := start P d z
  have he : Fintype.card E ≤ Fintype.card (L ⊕ E) := by rw [Fintype.card_sum]; omega
  have hu' : dim (L ⊕ E) ≤ u := by unfold dim; rw [Fintype.card_sum]; omega
  have h0 : 0 < x none := by simp [x,start,hd]
  have hb' : (x none).toNat ≤ 2^(b+3) := by
    rw [Int.toNat_le]
    simp only [x,start,pow_add,Int.natCast_mul]
    have hh : (d:ℤ) ≤ ↑((2:ℕ)^b) := by exact_mod_cast hb
    norm_num
    push_cast at hh
    omega
  obtain ⟨hr,hh⟩ := solve_spec hi ho ls hl he hu' hb' (start_cone hd hy hz hi)
  have hsize : R.data.length ≤ u := hr.size.trans hu'
  have hg (i : L ⊕ E) : real x (some i) / real x none ≤ complete P y i := by
    rw [show real x _ = _ from start_spec hd hy hz i]
    have ha : real x none = 6*(d:ℝ) := by simp [x,start,real]
    rw [ha,mul_div_cancel_left₀ _ (by positivity : 6*(d:ℝ) ≠ 0)]
    exact min_le_right _ _
  obtain ⟨hc,hm,hgrid⟩ := hr.law_spec h0
  obtain ⟨hp,hq⟩ := project_cover P y _ hc (fun i => (hm i).le.trans (hg i))
  have hbits : Output.den R x ≤ 2^(b+3+u*u) := by
    rw [Output.den,Int.toNat_le]
    exact_mod_cast hh
  let K : ChoiceList L u (b+3+u*u) :=
    ⟨(hr.law h0).map project,by change Fintype.card (Fin R.data.length) ≤ u; rwa [Fintype.card_fin],
      Output.den R x,(hr.scalar h0).1,hbits,hgrid⟩
  refine ⟨?_,?_,K,?_,rfl,hp,hq⟩
  · exact hr.lp.trans_le (Nat.mul_le_mul hsize hs)
  · exact hr.sep.trans_le (Nat.mul_le_mul_right _ hsize)
  · exact Fintype.card_fin _

end WTAP.Time.Decomp

#print axioms WTAP.Time.Decomp.start_cone
#print axioms WTAP.Time.Decomp.localList_spec
