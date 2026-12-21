module

public import Uniform.Frontier.BinarySlices
public import Uniform.Frontier.BinaryBound

@[expose] public section


/-! # From integer slice checks to a simultaneous distribution and gap bound -/
namespace WTAP.BinaryEnvelope.Slices
open Price (Bonus)
open Finset

variable {d : Slices}

private theorem Valid.ready (h : d.Valid) (b : ℕ) (hb : b < d.base.B) (j : Bool) :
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
  have hμ : 0 ≤ (d.base.μ:ℝ)/d.base.C := (d.atRow 0).lower (h.header 0 h.pos)
  refine grid_diagonal_at s (fun z => d.Y z q) (interpolate d.base.M d.base.C (d.base.pay b j))
    hn hμ (fun u hu => hP.nonneg _ hu.1 hu.2) (h.anti_Y q hq) (h.upper q hq)
    ?_ ⟨hq,hq'⟩ hr ha he ?_
  · intro i hi x u hn' hh hx
    dsimp only [Y]
    rw [interp_grid hn _ _ hi.le,interp_grid hn _ _ hi]
    exact interp_cell hn _ _ hi hn' hh hx
  · intro i l hil hl hu
    dsimp only [Y]
    rw [hs,interp_grid hn _ _ (hil.le.trans hl),interp_grid hn _ _ hl,
      interp_grid hn _ _ (Nat.succ_le_of_lt hil |>.trans hl)]
    have hit := h.interval hmem
    refine h.grid _ (h.index_lt hq) b hb j i l hil hl q ⟨hit.1,?_⟩ hu
    change q ≤ (↑(min (d.cut (d.index q+1)) (d.base.cap b j)) : ℝ)/d.base.M
    have hm : (0:ℝ) < d.base.M := Nat.cast_pos.mpr hM
    rw [Nat.cast_min,le_div_iff₀ hm]
    exact le_min ((le_div_iff₀ hm).mp hit.2) ((le_div_iff₀ hm).mp hq')

theorem Valid.certificate (h : d.Valid) :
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
  · exact (d.atRow 0).forks (Y := d.Y) hd h.ready

variable (d : Slices)

theorem certificate (h : d.accept = true) :
    Sliced.Certificate ((d.base.g:ℝ)/d.base.C) ((d.base.μ:ℝ)/d.base.C)
      ((d.base.k:ℝ)/d.base.C) d.Y :=
  (of_accept h).certificate

noncomputable def factor := d.base.factor

theorem rounding (h : d.accept = true) :
    BinaryExpansion.BinaryRounding d.factor :=
  (d.certificate h).binary

open Undirected

variable {V E L : Type} [Fintype V] [Fintype E] [Fintype L] {T : E → Bool → V}

theorem distribution (h : d.accept = true) (hT : IsTree T) (ends : L → Bool → V) {x : L → ℝ}
    (hx : Cut (path T ends) x) :
    ∃ Q : Law L, (∀ s, 0 < Q.p s → Augments T ends s) ∧
      (∀ l, Q.marg l ≤ d.factor * x l) :=
  (d.certificate h).distribution hT ends hx

theorem gap (h : d.accept = true) (hT : IsTree T) (ends : L → Bool → V) {x : L → ℝ}
    (hx : Cut (path T ends) x) (c : L → ℝ) (hc : ∀ l, 0 ≤ c l) :
    ∃ S, Augments T ends S ∧ ∑ l ∈ S, c l ≤ d.factor * ∑ l, c l * x l :=
  (d.certificate h).gap hT ends hx c hc

#print axioms certificate
#print axioms rounding
#print axioms distribution
#print axioms gap
end WTAP.BinaryEnvelope.Slices
