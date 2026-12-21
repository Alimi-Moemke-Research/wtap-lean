module

public import Run.RowsCore
public import Taper.Result

@[expose] public section

/-! Extract the individual profile guarantees from the checked compact table.
The same numerical proof supplies both the software constants and the scalar
inequalities. -/
namespace WTAP.Frontier.RowCalc
open BinaryEnvelope Price

structure Checked (t : Slices) : Prop where
  ok : t.Valid Sharp.exactGrid
  scale : t.base.C = 100000000
  gm : (t.base.g:ℝ)/t.base.C = g
  mu : (t.base.μ:ℝ)/t.base.C = μ
  cap : (t.base.k:ℝ)/t.base.C = k
  nonneg : ∀ j < t.y.size, ∀ i, 0 ≤ raw (t.row j) i

private theorem past {v : Array ℤ} {i : ℕ} (h : v.size ≤ i) : raw v i = 0 := by
  simp [raw,not_lt.mpr h]

open Taper Taper.Result BinaryEnvelope.Packed in
theorem checked_exists : ∃ t, Checked t := by
  refine ⟨make d (profiles book) ys, valid_table basic limits curves
    (fun b hb => (book b (Nat.zero_le _) (by simpa using hb)).property.2),
    rfl,?_,?_,?_,?_⟩
  · change ((79553131:ℕ):ℝ)/(100000000:ℕ) = g
    norm_num [g]
  · change ((53222435:ℕ):ℝ)/(100000000:ℕ) = μ
    norm_num [μ]
  · change ((5390383:ℕ):ℝ)/(100000000:ℕ) = k
    norm_num [k]
  · intro j hj i
    have hj' : j < d.Q := by simpa only [make,Array.size_ofFn] using hj
    rw [decoded _ _ _ _ hj']
    by_cases hi : i < d.N + 1
    · rw [raw_decode _ _ _ hi]
      exact Int.natCast_nonneg _
    · rw [past (by simp only [decode,Array.size_ofFn];exact not_lt.mp hi)]

variable {t : Slices}

theorem Checked.certificate (h : Checked t) : Sliced.Certificate g μ k t.Y := by
  rw [← h.gm,← h.mu,← h.cap]
  exact Sharp.of_valid h.ok

theorem Checked.blocks (h : Checked t) {b : ℕ} (hb : b < t.base.B) : t.base.blockChecks b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ha⟩ := h.ok.head
  exact ha ⟨b,hb⟩

theorem Checked.wire_nonneg (h : Checked t) {b : ℕ} (hb : b < t.base.B) (j : Bool)
    (i : ℕ) : 0 ≤ raw (t.base.pay b j) i := by
  obtain ⟨_,_,he,_,_,_,_,hn,_⟩ := (h.blocks hb).1 j
  by_cases hi : i < t.base.cap b j + 1
  · exact hn ⟨i,hi⟩
  · rw [past (he.le.trans (not_lt.mp hi))]

noncomputable section

def pay (t : Slices) (b : ℕ) (j : Bool) :=
  interpolate t.base.M t.base.C (t.base.pay b j)

def quota (t : Slices) (b : ℕ) (j : Bool) :=
  (t.base.cap b j : ℝ) / t.base.M

structure Prices (t : Slices) (s : ℕ → Bool → Side g) : Prop where
  rate : ∀ b < t.base.B, ∀ j, (s b j).W = interpolate t.base.W t.base.C (t.base.env b j)
  bonus : ∀ b < t.base.B, ∀ j, Bonus (pay t b j) (quota t b j)
  diagonal : ∀ b < t.base.B, ∀ j, Sliced.Diagonal (s b j) (pay t b j) t.Y μ (quota t b j)

private theorem ready (h : Checked t) {b : ℕ} (hb : b < t.base.B) (j : Bool) :
    ∃ s : Side g, s.W = interpolate t.base.W t.base.C (t.base.env b j) ∧
      Bonus (pay t b j) (quota t b j) ∧
      Sliced.Diagonal s (pay t b j) t.Y μ (quota t b j) := by
  obtain ⟨_,hW,hM,_⟩ := h.ok.head
  have side := (h.blocks hb).1 j
  obtain ⟨s,hs⟩ := t.base.envelope hW side
  rw [← h.gm,← h.mu]
  refine ⟨s,hs,t.base.payment hM side,?_⟩
  intro q r a hq hq' hr ha he
  have hmem : q ∈ Set.Icc (0:ℝ) 1 :=
    ⟨hq,hr.trans ((le_add_of_nonneg_right ha.le).trans he)⟩
  have hit := h.ok.interval hmem
  rw [hs]
  exact h.ok.grid _ (h.ok.index_lt hq) b hb j q r a hit.1 hit.2 hq' hr ha he

theorem Checked.prices (h : Checked t) : ∃ s, Prices t s := by
  have hb : 0 < t.base.B := h.ok.head.2.2.2.2.1
  choose s hs using fun b : Fin t.base.B => ready h b.isLt
  let f (b : ℕ) := s (if z : b < t.base.B then ⟨b,z⟩ else ⟨0,hb⟩)
  refine ⟨f,?_,?_,?_⟩
  · intro b h' j
    simp only [f,dite_eq_left h']
    exact (hs ⟨b,h'⟩ j).1
  · intro b h' j
    exact (hs ⟨b,h'⟩ j).2.1
  · intro b h' j
    simp only [f,dite_eq_left h']
    exact (hs ⟨b,h'⟩ j).2.2

structure Fits (t : Slices) (b : ℕ) (z : ℝ) : Prop where
  valid : b < t.base.B
  lo : (t.base.left b : ℝ) ≤ z*t.base.M
  hi : z*t.base.M ≤ (↑(t.base.left b+t.base.width) : ℝ)

theorem Fits.bounds {s : ℕ → Bool → Side g} {b : ℕ} {z : ℝ}
    (f : Fits t b z) (h : Checked t) (p : Prices t s) :
    z ≤ quota t b false ∧ 1-z ≤ quota t b true ∧
    pay t b false z + pay t b true (1-z) ≤ k ∧
    BinaryEnvelope.Compatible (s b false) (s b true) := by
  have hh := h.blocks f.valid
  obtain ⟨_,hW,hM,_⟩ := h.ok.head
  have hc : t.base.left b + t.base.width ≤ t.base.M := (hh.1 false).1
  have hm : (0:ℝ) < t.base.M := Nat.cast_pos.mpr hM
  refine ⟨(le_div_iff₀ hm).mpr f.hi,?_,?_,?_⟩
  · apply (le_div_iff₀ hm).mpr
    change (1-z)*t.base.M ≤ (↑(t.base.M - t.base.left b) : ℝ)
    rw [Nat.cast_sub (show t.base.left b ≤ t.base.M by omega)]
    linarith only [f.lo]
  · rw [← h.cap]
    exact interp_coupled hM hc
      (fun i l r => scale_sum t.base.C (hh.2.2 ⟨i,by omega⟩ l r)) f.lo f.hi
  · intro x hx
    rw [p.rate _ f.valid,p.rate _ f.valid,← h.gm]
    refine interp_coupled (l := 0) hW (le_refl t.base.W)
      (fun i _ r => scale_sum t.base.C (hh.2.1 ⟨i,Nat.lt_succ_of_le r⟩)) ?_ ?_
    · rw [Nat.cast_zero]
      exact mul_nonneg hx.1 (Nat.cast_nonneg _)
    · exact mul_le_of_le_one_left (Nat.cast_nonneg _) hx.2

end
end WTAP.Frontier.RowCalc
