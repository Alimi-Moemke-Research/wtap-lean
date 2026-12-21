module

public import Uniform.Frontier.RealBranchGrid

@[expose] public section


/-!
Scalar verification with variable activation q. Within a bonus cell
and a profile cell each alternative is affine. Their minimum can be
bounded below by testing just the endpoints of the intersection.
-/

namespace WTAP.BinaryEnvelope

def CellAffine (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ i : ℕ, i < n → ∃ a b : ℝ, ∀ x : ℝ, (i : ℝ) ≤ x*n → x*n ≤ (i : ℝ)+1 →
    f x = a*x+b

def TestKnot (M W : ℕ) (b μ l q : ℝ) : Prop :=
  q = 0 ∨ q = l ∨ (∃ i : ℕ, i ≤ M ∧ q = (i : ℝ)/M) ∨
    ∃ i : ℕ, i ≤ W ∧ q = (b-(i : ℝ)/W)/μ

private theorem cell_at {n : ℕ} {f : ℝ → ℝ} (hn : 0 < n) (hf : CellAffine n f)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ i : ℕ, i < n ∧ (i : ℝ)/n ≤ x ∧ x ≤ ((i+1 : ℕ) : ℝ)/n ∧
      ∃ a b : ℝ, ∀ y : ℝ, (i : ℝ)/n ≤ y → y ≤ ((i+1 : ℕ) : ℝ)/n → f y = a*y+b := by
  let i := Grid.cell n x
  have hi : i < n := Grid.cell_lt hn x
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hl : (i : ℝ) ≤ x*n := sub_nonneg.mp (Grid.weight_nonneg n hx)
  have hu : x*n ≤ ((i+1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, add_comm]
    exact sub_le_iff_le_add.mp (Grid.weight_le_one hn hx')
  obtain ⟨a,b,h⟩ := hf i hi
  refine ⟨i,hi,(div_le_iff₀ hn').mpr hl,(le_div_iff₀ hn').mpr hu,a,b,?_⟩
  intro y hyl hyu
  apply h y ((div_le_iff₀ hn').mp hyl)
  simpa only [Nat.cast_add, Nat.cast_one] using (le_div_iff₀ hn').mp hyu

private theorem between {u v q d a c : ℝ} (hu : u ≤ q) (hv : q ≤ v)
    (hl : d ≤ a*u+c) (hr : d ≤ a*v+c) : d ≤ a*q+c := by
  rcases le_total 0 a with ha|ha
  · exact hl.trans (add_le_add_left (mul_le_mul_of_nonneg_left hu ha) _)
  · exact hr.trans (add_le_add_left (mul_le_mul_of_nonpos_left hv ha) _)

private theorem local_test {d A k q u v a c p z : ℝ} (hu : u ≤ q) (hv : q ≤ v)
    (hl : d ≤ A * (a*u+c) + min k (p*u+z))
    (hr : d ≤ A * (a*v+c) + min k (p*v+z)) :
    d ≤ A * (a*q+c) + min k (p*q+z) := by
  rw [← min_add_add_left, le_min_iff] at hl hr ⊢
  constructor
  · have step : d ≤ A*a*q + (A*c+k) :=
      between hu hv (by linarith only [hl.1]) (by linarith only [hr.1])
    linarith only [step]
  · have step : d ≤ (A*a+p)*q + (A*c+z) :=
      between hu hv (by linarith only [hl.2]) (by linarith only [hr.2])
    linarith only [step]

private theorem knot_max {M W : ℕ} {b μ l q r : ℝ}
    (hq : TestKnot M W b μ l q) (hr : TestKnot M W b μ l r) :
    TestKnot M W b μ l (max q r) := by
  rcases le_total q r with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private theorem knot_min {M W : ℕ} {b μ l q r : ℝ}
    (hq : TestKnot M W b μ l q) (hr : TestKnot M W b μ l r) :
    TestKnot M W b μ l (min q r) := by
  rcases le_total q r with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

private theorem profile_at {M W : ℕ} {b μ l q : ℝ} {V : ℝ → ℝ}
    (hW : 0 < W) (hμ : 0 < μ) (hb : b ≤ 1) (hV : CellAffine W V)
    (hq : 0 ≤ q) (hql : q ≤ l) :
    ∃ u v a c : ℝ, u ≤ q ∧ q ≤ v ∧ TestKnot M W b μ l u ∧ TestKnot M W b μ l v ∧
      ∀ y : ℝ, u ≤ y → y ≤ v → V (max (b-μ*y) 0) = a*y+c := by
  rcases le_total (b-μ*q) 0 with h|h
  · refine ⟨(b-(0 : ℕ)/ (W : ℝ))/μ, l, 0, V 0, ?_, hql,
      .inr (.inr (.inr ⟨0,Nat.zero_le _,rfl⟩)), .inr (.inl rfl), ?_⟩
    · simp only [Nat.cast_zero, zero_div, sub_zero, div_le_iff₀ hμ]
      linarith
    · intro y hy _
      simp only [Nat.cast_zero, zero_div, sub_zero, div_le_iff₀ hμ] at hy
      rw [max_eq_right (by linarith only [hy] : b-μ*y ≤ 0), zero_mul, zero_add]
  · have ht : b-μ*q ≤ 1 := (sub_le_self _ (mul_nonneg hμ.le hq)).trans hb
    obtain ⟨i,hi,hu,hv,a,c,hf⟩ := cell_at hW hV h ht
    refine ⟨(b-((i+1 : ℕ) : ℝ)/W)/μ, (b-(i : ℝ)/W)/μ, -(a*μ), a*b+c, ?_, ?_,
      .inr (.inr (.inr ⟨i+1,hi,rfl⟩)), .inr (.inr (.inr ⟨i,hi.le,rfl⟩)), ?_⟩
    · apply (div_le_iff₀ hμ).mpr
      linarith only [hv]
    · apply (le_div_iff₀ hμ).mpr
      linarith only [hu]
    · intro y hl hr
      have hy : (i : ℝ)/W ≤ b-μ*y := by linarith only [(le_div_iff₀ hμ).mp hr]
      have hy' : b-μ*y ≤ ((i+1 : ℕ) : ℝ)/W := by linarith only [(div_le_iff₀ hμ).mp hl]
      have h0 : 0 ≤ (i : ℝ)/W := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [max_eq_left (h0.trans hy), hf _ hy hy']
      ring

/-- The activation interval may be restricted to any two of its knots. -/
theorem of_knots_between {M W : ℕ} {d A b μ l lo hi : ℝ} {P V : ℝ → ℝ}
    (hM : 0 < M) (hW : 0 < W) (hμ : 0 < μ) (hb : b ≤ 1) (hl : l ≤ 1)
    (hP : CellAffine M P) (hV : CellAffine W V)
    (hlow : 0 ≤ lo) (hhigh : hi ≤ l)
    (klo : TestKnot M W b μ l lo) (khi : TestKnot M W b μ l hi)
    (test : ∀ q : ℝ, lo ≤ q → q ≤ hi → TestKnot M W b μ l q →
      d ≤ A * V (max (b-μ*q) 0) + min (μ*A) (P q))
    {q : ℝ} (hq : lo ≤ q) (hql : q ≤ hi) :
    d ≤ A * V (max (b-μ*q) 0) + min (μ*A) (P q) := by
  obtain ⟨i,hi₀,hs,ht,p,z,hp⟩ := cell_at hM hP (hlow.trans hq) (hql.trans (hhigh.trans hl))
  obtain ⟨u,v,a,c,hu,hv,ku,kv,hf⟩ := profile_at (M := M) hW hμ hb hV (hlow.trans hq) (hql.trans hhigh)
  let r := max (max ((i : ℝ)/M) u) lo
  let s := min (min (((i+1 : ℕ) : ℝ)/M) v) hi
  have hr : r ≤ q := max_le (max_le hs hu) hq
  have hs' : q ≤ s := le_min (le_min ht hv) hql
  have hrs := hr.trans hs'
  have hr0 : lo ≤ r := le_max_right _ _
  have hsl : s ≤ hi := min_le_right _ _
  have kr : TestKnot M W b μ l r := knot_max (knot_max (.inr (.inr (.inl ⟨i,hi₀.le,rfl⟩))) ku) klo
  have ks : TestKnot M W b μ l s :=
    knot_min (knot_min (.inr (.inr (.inl ⟨i+1,hi₀,rfl⟩))) kv) khi
  have aux (y : ℝ) (hy : r ≤ y) (hy' : y ≤ s) (ky : TestKnot M W b μ l y) :
      d ≤ A*(a*y+c) + min (μ*A) (p*y+z) := by
    have result := test y (hr0.trans hy) (hy'.trans hsl) ky
    have left := max_le_iff.mp (max_le_iff.mp hy).1
    have right := le_min_iff.mp (le_min_iff.mp hy').1
    rwa [hp y left.1 right.1, hf y left.2 right.2] at result
  rw [hp q hs ht, hf q hu hv]
  exact local_test hr hs' (aux r le_rfl hrs kr) (aux s hrs le_rfl ks)

/-- A fixed target requires only the bonus knots, the inverse images
of the envelope knots, and the endpoints of the activation interval. -/
theorem of_knots {M W : ℕ} {d A b μ l : ℝ} {P V : ℝ → ℝ}
    (hM : 0 < M) (hW : 0 < W) (hμ : 0 < μ) (hb : b ≤ 1) (hl : l ≤ 1)
    (hP : CellAffine M P) (hV : CellAffine W V)
    (test : ∀ q : ℝ, 0 ≤ q → q ≤ l → TestKnot M W b μ l q →
      d ≤ A * V (max (b-μ*q) 0) + min (μ*A) (P q))
    {q : ℝ} (hq : 0 ≤ q) (hql : q ≤ l) :
    d ≤ A * V (max (b-μ*q) 0) + min (μ*A) (P q) :=
  of_knots_between hM hW hμ hb hl hP hV le_rfl le_rfl (.inl rfl) (.inr (.inl rfl)) test hq hql

#print axioms of_knots_between
#print axioms of_knots
end WTAP.BinaryEnvelope
