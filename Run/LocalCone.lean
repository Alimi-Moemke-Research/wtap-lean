module

public import Run.LocalSpec

@[expose] public section

/-!
For two laminar families the residual can be taken to be exactly the
uncovered part of each unit row. The original signed separator and
the walk on faces then suffice. The multiplier bound below is independent
of both the incoming mass and the sizes of the supplied offers.
-/
namespace WTAP.Frontier.ExactLocal
open WTAP.Time Decomp Finset Local Algorithm

variable {L E : Type} [Fintype L] [Fintype E] [DecidableEq E] [DecidableEq L]
  {P : L → Finset E}

def initialPoint (P : L → Finset E) (d : ℕ) (z : L → ℤ) : Decomp.Data (L ⊕ E)
  | none => d
  | some (.inl l) => min (d : ℤ) (z l)
  | some (.inr e) => (d : ℤ) - min (∑ l, if e ∈ P l then z l else 0) d

omit [Fintype E] [DecidableEq L] in
theorem initialPoint_spec {d : ℕ} (hd : 0 < d) {y : L → ℝ} (hy : ∀ l, 0 ≤ y l)
    {z : L → ℤ} (hz : ∀ l, (z l : ℝ) = d * y l) (i : L ⊕ E) :
    real (initialPoint P d z) (some i) = (d:ℝ) * min 1 (Binary.complete P y i) := by
  have h : 0 < (d:ℝ) := by exact_mod_cast hd
  rcases i with l | e
  · simp only [Binary.complete,Sum.elim_inl,real,initialPoint,Int.cast_min,
      Int.cast_natCast,hz,mul_min_of_nonneg _ _ h.le,mul_one]
  · have hm : 1 - min (Local.load P y e) 1 ≤ 1 :=
      sub_le_self _ (le_min (load_nonneg P hy e) zero_le_one)
    have he : ((∑ l, if e ∈ P l then z l else 0 : ℤ):ℝ) = d * Local.load P y e := by
      simp [Local.load,mul_sum,Int.cast_ite,hz,mul_ite]
    simp only [Binary.complete,Sum.elim_inr,min_eq_right hm,real,initialPoint,
      Int.cast_min,Int.cast_sub,Int.cast_natCast,he,mul_sub,mul_one,
      mul_min_of_nonneg _ _ h.le]

omit [DecidableEq L] in
theorem initialCone {d : ℕ} (hd : 0 < d) {y : L → ℝ} (hy : ∀ l, 0 ≤ y l)
    {z : L → ℤ} (hz : ∀ l, (z l : ℝ) = d * y l)
    (hi : OddIntegral (augment P)) (ht : Binary.TwoLaminar P) :
    Cone (augment P) (real (initialPoint P d z)) := by
  let v : Decomp.Vec (L ⊕ E) := fun j => match j with
    | none => 1
    | some i => min 1 (Binary.complete P y i)
  have hc : Cone (augment P) v :=
    (cone_one hi rfl).mpr (box_decomposition hi (Binary.complete_feasible ht hy))
  have he : real (initialPoint P d z) = (d:ℝ) • v := by
    ext i
    cases i
    · simp [real,initialPoint,v]
    · exact initialPoint_spec hd hy hz _
  rw [he]
  exact hc.smul (Nat.cast_nonneg _)

def compute (C : Active.KernelBound) (lab : Fin (Fintype.card (L ⊕ E)) ≃ (L ⊕ E))
    (P : L → Finset E) (s : Decomp.Sep (L ⊕ E) E) (d u b : ℕ) (z : L → ℤ) : Choice L :=
  let x := initialPoint P d z
  emit (direct C lab (augmented P) s (precision u b) (dim (L ⊕ E)) x) x

theorem compute_spec (C : Active.KernelBound) (lab : Fin (Fintype.card (L ⊕ E)) ≃ (L ⊕ E))
    {d u b : ℕ} (hd : 0 < d) (hb : d ≤ 2^b)
    {y : L → ℝ} (hy : ∀ l, 0 ≤ y l)
    {z : L → ℤ} (hz : ∀ l, (z l : ℝ) = d * y l)
    (hi : OddIntegral (augment P)) (ht : Binary.TwoLaminar P)
    {s : Decomp.Sep (L ⊕ E) E} (hs : IsSep (augment P) s)
    (hu : 1 + Fintype.card L + Fintype.card E ≤ u) :
    let Q := compute C lab P s d u b z
    Q.entries.length ≤ u ∧
    (∃ k : ℕ, 0 < k ∧ k ≤ 2^(u*u) ∧ Q.denom = d*k) ∧
    ∃ K : ChoiceList L u (b+u*u), Represents Q K ∧
      (∀ l, K.list.prob (fun S => l ∈ S) ≤ y l) ∧
      ∀ e, min (Local.load P y e) 1 ≤ K.list.prob (fun S => Hits P S e) := by
  let x := initialPoint P d z
  let r := direct C lab (augmented P) s (precision u b) (dim (L ⊕ E)) x
  have he : Fintype.card E ≤ Fintype.card (L ⊕ E) := by rw [Fintype.card_sum]; omega
  have hu' : dim (L ⊕ E) ≤ u := by unfold dim; rw [Fintype.card_sum]; omega
  have h0 : 0 < x none := by simp [x,initialPoint,hd]
  have hb' : (x none).toNat ≤ 2^b := by simpa [x,initialPoint] using hb
  obtain ⟨hr,hh,_,_⟩ := direct_full C lab hi hs he hu' hb' (initialCone hd hy hz hi ht)
  have hsize : r.1.data.length ≤ u := hr.size.trans hu'
  have hg (i : L ⊕ E) : real x (some i) / real x none ≤ Binary.complete P y i := by
    rw [show real x _ = _ from initialPoint_spec hd hy hz i]
    have ha : real x none = (d:ℝ) := by simp [x,initialPoint,real]
    rw [ha,mul_div_cancel_left₀ _ (by positivity : (d:ℝ) ≠ 0)]
    exact min_le_right _ _
  obtain ⟨hc,hm,hgrid⟩ := hr.law_spec h0
  obtain ⟨hp,hq⟩ := Binary.project_cover P y _ hc (fun i => (hm i).le.trans (hg i))
  have hbits : Output.den r.1 x ≤ 2^(b+u*u) := by
    rw [Output.den,Int.toNat_le]
    exact_mod_cast hh
  let K : ChoiceList L u (b+u*u) :=
    ⟨(hr.law h0).map project,by change Fintype.card (Fin r.1.data.length) ≤ u; rwa [Fintype.card_fin],
      Output.den r.1 x,(hr.scalar h0).1,hbits,hgrid⟩
  refine ⟨?_,⟨r.1.factor.toNat,by have hp : 0 < r.1.factor := hr.scale.1; omega,?_,?_⟩,K,⟨rfl,?_,?_⟩,hp,hq⟩
  · simp only [compute,emit,List.length_map]; exact hsize
  · have ht : (mulCap (L ⊕ E) E)^dim (L ⊕ E) ≤ (2:ℕ)^(u*u) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left ((cap_bits he).trans
        (Nat.pow_le_pow_right (by decide) hu')) _).trans (Nat.pow_le_pow_right (by positivity) hu')
    rw [Int.toNat_le]
    exact hr.scale.2.trans (by exact_mod_cast ht)
  · change (r.1.factor * (d:ℤ)).toNat = d * r.1.factor.toNat
    have hpos : 0 ≤ r.1.factor := hr.scale.1.le
    rw [Int.toNat_mul hpos (Int.natCast_nonneg _),Int.toNat_natCast,mul_comm]
  · let φ : Fin r.1.data.length ≃ Fin (emit r x).entries.length :=
      finCongr (by simp [emit])
    refine ⟨φ,?_⟩
    intro i
    change Fin r.1.data.length at i
    change project r.1.data[i.val].1 = _ ∧ (r.1.data[i.val].2:ℝ) / _ = _
    simp [compute,emit,φ,forget_eq]
    exact ⟨rfl,rfl⟩
  · intro a ha
    obtain ⟨t,ht',rfl⟩ := List.mem_map.mp ha
    exact (hr.valid _ ht').1

#print axioms compute_spec

end WTAP.Frontier.ExactLocal
