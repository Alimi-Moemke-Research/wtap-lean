module

public import Sharp.Targets

@[expose] public section


/-! No numerical or tree-specific hypothesis beyond acceptance of the
integer data is needed to deduce the binary rounding theorem. -/
namespace WTAP.BinaryEnvelope.Sharp
open Price (Bonus)
open BinarySuffix
variable {d : Slices}

theorem valid (h : accept d = true) : d.Valid exactGrid := by
  obtain ⟨hs,ha⟩ := Bool.and_eq_true_iff.mp h
  have hh (i : ℕ) (hi : i < d.y.size) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp ha i (List.mem_range.mpr hi))
  refine ⟨of_decide_eq_true hs,fun i hi => (Bool.and_eq_true_iff.mp (hh i hi).1).1,?_⟩
  intro i hi b hb s
  obtain ⟨ht,hb'⟩ := hh i hi
  obtain ⟨hd,hμ⟩ := Bool.and_eq_true_iff.mp ht
  have h₀ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hb' b (List.mem_range.mpr hb))
  exact branch_sound hd (of_decide_eq_true hμ) hb (by cases s; exact h₀.1; exact h₀.2)

private theorem ready (h : d.Valid exactGrid) (b : ℕ) (hb : b < d.base.B) (j : Bool) :
    ∃ s : Side ((d.base.g:ℝ)/d.base.C), s.W = interpolate d.base.W d.base.C (d.base.env b j) ∧
      Bonus (interpolate d.base.M d.base.C (d.base.pay b j)) ((d.base.cap b j : ℝ)/d.base.M) ∧
      Sliced.Diagonal s (interpolate d.base.M d.base.C (d.base.pay b j)) d.Y
        ((d.base.μ:ℝ)/d.base.C) ((d.base.cap b j : ℝ)/d.base.M) := by
  obtain ⟨_,hW,hM,_,_,_,_,_,_,_,_,_,_,_,_,hb'⟩ := h.head
  have hn : 0 < d.base.N := h.head.1
  have side : d.base.sideChecks b j := (hb' ⟨b,hb⟩).1 j
  obtain ⟨s,hs⟩ := d.base.envelope hW side
  have hP := d.base.payment hM side
  refine ⟨s,hs,hP,?_⟩
  intro q r a hq hq' hr ha he
  have hmem : q ∈ Set.Icc (0:ℝ) 1 :=
    ⟨hq,hr.trans ((le_add_of_nonneg_right ha.le).trans he)⟩
  have hit := h.interval hmem
  rw [hs]
  exact h.grid _ (h.index_lt hq) b hb j q r a hit.1 hit.2 hq' hr ha he

theorem of_valid (h : d.Valid exactGrid) :
    Sliced.Certificate ((d.base.g:ℝ)/d.base.C) ((d.base.μ:ℝ)/d.base.C)
      ((d.base.k:ℝ)/d.base.C) d.Y := by
  obtain ⟨hn,_,_,_,_,_,_,hg,_,hk,_⟩ := h.head
  have hd := h.header 0 h.pos
  have hμ : 0 ≤ (d.base.μ:ℝ)/d.base.C := (d.atRow 0).lower hd
  change 0 ≤ d.base.g at hg
  change 0 ≤ d.base.k at hk
  refine ⟨div_nonneg (by exact_mod_cast hg) (Nat.cast_nonneg _),hμ,
    div_nonneg (by exact_mod_cast hk) (Nat.cast_nonneg _),?_,?_,h.mono_Y,
    h.start _ le_rfl,h.end_bound,?_⟩
  · intro q hq
    exact (interp_cont hn d.base.C (d.row (d.index q))).mono
      (Set.Icc_subset_Icc hq.1 le_rfl)
  · intro q hq r hr
    exact h.upper q hq.1 r ⟨hq.1.trans hr.1,hr.2⟩
  · exact (d.atRow 0).forks (Y := d.Y) hd (ready h)

theorem certificate (h : accept d = true) :
    Sliced.Certificate ((d.base.g:ℝ)/d.base.C) ((d.base.μ:ℝ)/d.base.C)
      ((d.base.k:ℝ)/d.base.C) d.Y :=
  of_valid (valid h)

theorem rounding (h : accept d = true) : BinaryExpansion.BinaryRounding d.factor :=
  (certificate h).binary

open Undirected

theorem gap (h : accept d = true) {V E L : Type} [Fintype V] [Fintype E] [Fintype L]
    {T : E → Bool → V} (hT : IsTree T) (ends : L → Bool → V)
    {x : L → ℝ} (hx : Cut (path T ends) x) (c : L → ℝ) (hc : ∀ l, 0 ≤ c l) :
    ∃ S, Augments T ends S ∧ ∑ l ∈ S, c l ≤ d.factor * ∑ l, c l * x l :=
  (certificate h).gap hT ends hx c hc

#print axioms certificate
#print axioms rounding
#print axioms gap
end WTAP.BinaryEnvelope.Sharp
