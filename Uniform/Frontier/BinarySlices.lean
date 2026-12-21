module

public import Uniform.Frontier.BinarySlicesKernel
public import Uniform.Frontier.BinarySliceCheck
public import Uniform.Frontier.BinarySliceGrid
public import Uniform.Frontier.BinaryCertificate
public import Uniform.Frontier.BinarySliced

@[expose] public section


/-! # Selecting a slice at the current activation mass

All slices share a single collection of branch tables. The last slice
whose left endpoint is at most the current mass is selected. This also
settles ties at knots and the right endpoint one. -/
namespace WTAP.BinaryEnvelope

namespace Slices

noncomputable section
open Finset
open scoped Classical

variable {d : Slices}

/-- All side-dependent functions are defined from the base data.
The potential field of the base data is ignored. -/
structure Valid (d : Slices) (test : Data → ℕ → ℕ → ℕ → Bool → Prop := Data.sliceGrid) : Prop where
  boundaries : d.shape
  header : ∀ i, i < d.y.size → (d.atRow i).header = true
  grid : ∀ i, i < d.y.size → ∀ b, b < d.base.B → ∀ j,
    test (d.atRow i) (d.cut i) (d.cut (i+1)) b j

theorem of_accept (h : d.accept = true) : d.Valid := by
  obtain ⟨hshape,ht⟩ := Bool.and_eq_true_iff.mp h
  have hh (i : ℕ) (hi : i < d.y.size) :=
    List.all_eq_true.mp ht i (List.mem_range.mpr hi)
  exact ⟨of_decide_eq_true hshape,
    fun i hi => (d.atRow i).acceptSlice_header _ _ (hh i hi),
    fun i hi => (d.atRow i).acceptSlice_grid _ _ (hh i hi)⟩

variable {test : Data → ℕ → ℕ → ℕ → Bool → Prop}

theorem Valid.pos (h : d.Valid test) : 0 < d.y.size := h.boundaries.1

theorem Valid.head (h : d.Valid test) : (d.atRow 0).checks :=
  of_decide_eq_true (h.header 0 h.pos)

def level (d : Slices) (i : ℕ) : ℝ := (d.cut i : ℝ)/d.base.M

def indices (d : Slices) (q : ℝ) : Finset ℕ :=
  (range d.y.size).filter (fun i => d.level i ≤ q)

def index (d : Slices) (q : ℝ) : ℕ :=
  if h : (d.indices q).Nonempty then (d.indices q).max' h else 0

def Y (d : Slices) (r q : ℝ) : ℝ :=
  interpolate d.base.N d.base.C (d.row (d.index q)) r

theorem Valid.nonempty (h : d.Valid test) {q : ℝ} (hq : 0 ≤ q) :
    (d.indices q).Nonempty :=
  ⟨0,mem_filter.mpr ⟨mem_range.mpr h.pos,
    by simpa [level,h.boundaries.2.2.1] using hq⟩⟩

theorem Valid.index_mem (h : d.Valid test) {q : ℝ} (hq : 0 ≤ q) : d.index q ∈ d.indices q := by
  rw [index,dite_eq_left (h.nonempty hq)]
  exact max'_mem _ _

theorem Valid.index_lt (h : d.Valid test) {q : ℝ} (hq : 0 ≤ q) : d.index q < d.y.size :=
  mem_range.mp (mem_filter.mp (h.index_mem hq)).1

theorem Valid.mono_index (h : d.Valid test) {q t : ℝ} (hq : 0 ≤ q) (ht : q ≤ t) :
    d.index q ≤ d.index t := by
  have hm := mem_filter.mp (h.index_mem hq)
  rw [show d.index t = _ from dite_eq_left (h.nonempty (hq.trans ht))]
  exact le_max' _ _ (mem_filter.mpr ⟨hm.1, hm.2.trans ht⟩)

theorem Valid.interval (h : d.Valid test) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) :
    d.level (d.index q) ≤ q ∧ q ≤ d.level (d.index q + 1) := by
  refine ⟨(mem_filter.mp (h.index_mem hq.1)).2,?_⟩
  have hi := h.index_lt hq.1
  rcases (show d.index q + 1 ≤ d.y.size from hi).eq_or_lt with he|hl
  · have hm : (d.base.M:ℝ) ≠ 0 := (Nat.cast_pos.mpr h.head.2.2.1).ne'
    rw [he,level,h.boundaries.2.2.2.1,div_self hm]
    exact hq.2
  · by_contra! hlt
    have hh : d.index q+1 ∈ d.indices q := mem_filter.mpr ⟨mem_range.mpr hl,hlt.le⟩
    have hle : d.index q+1 ≤ d.index q := by
      conv_rhs => rw [index,dite_eq_left (h.nonempty hq.1)]
      exact le_max' _ _ hh
    omega

theorem Valid.comparison (h : d.Valid test) {i j : ℕ} (hij : i ≤ j) (hj : j < d.y.size)
    (l : ℕ) (hl : l ≤ d.base.N) :
    entry d.base.C (d.row i) l ≤ entry d.base.C (d.row j) l := by
  induction hij with
  | refl => exact le_rfl
  | step hle ih =>
    refine (ih (by omega)).trans (scale_le _ ?_)
    exact (h.boundaries.2.2.2.2 ⟨_,by omega⟩).2 hj ⟨l,Nat.lt_succ_of_le hl⟩

theorem Valid.mono_Y (h : d.Valid test) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    MonotoneOn (d.Y r) (Set.Icc 0 r) := by
  intro q hq t ht hqt
  have hn : 0 < d.base.N := h.head.1
  have hm := h.comparison (h.mono_index hq.1 hqt) (h.index_lt ht.1)
  have hc := Grid.cell_lt hn r
  exact add_le_add (mul_le_mul_of_nonneg_left (hm _ hc.le)
    (sub_nonneg.mpr (Grid.weight_le_one hn hr.2)))
    (mul_le_mul_of_nonneg_left (hm _ hc) (Grid.weight_nonneg _ hr.1))

theorem Valid.start (h : d.Valid test) (q : ℝ) (hq : 0 ≤ q) : d.Y 0 q = 1 := by
  obtain ⟨hn,_,_,hC,_,_,_,_,_,_,_,hz,_⟩ := of_decide_eq_true (h.header _ (h.index_lt hq))
  change 0 < d.base.N at hn
  rw [Y, interpolate,Grid.interpolant_zero hn]
  change (raw (d.row (d.index q)) 0 : ℝ)/d.base.C = 1
  change raw (d.row (d.index q)) 0 = (d.base.C:ℤ) at hz
  change 0 < d.base.C at hC
  rw [hz,Int.cast_natCast,div_self (Nat.cast_pos.mpr hC : (0:ℝ) < d.base.C).ne']

theorem Valid.end_bound (h : d.Valid test) :
    d.Y 1 1 ≤ (d.base.μ:ℝ)/d.base.C - (d.base.k:ℝ)/d.base.C := by
  obtain ⟨hn,_,_,_,_,_,_,_,_,_,_,_,hf,_⟩ :=
    of_decide_eq_true (h.header _ (h.index_lt zero_le_one))
  change 0 < d.base.N at hn
  rw [Y,interpolate,Grid.interpolant_one hn,← sub_div,← Int.cast_sub]
  exact scale_le _ hf

theorem Valid.anti_Y (h : d.Valid test) (q : ℝ) (hq : 0 ≤ q) :
    AntitoneOn (fun r => d.Y r q) (Set.Icc (0:ℝ) 1) := by
  obtain ⟨hn,_,_,_,_,_,_,_,_,_,_,_,_,hm,_⟩ :=
    of_decide_eq_true (h.header _ (h.index_lt hq))
  exact interp_anti (n := d.base.N) (C := d.base.C) (v := d.row (d.index q))
    hn (fun i hi => scale_le d.base.C (hm ⟨i,hi⟩))

theorem Valid.upper (h : d.Valid test) (q : ℝ) (hq : 0 ≤ q) (r : ℝ)
    (hr : r ∈ Set.Icc (0:ℝ) 1) : d.Y r q ≤ 1 :=
  (h.anti_Y q hq ⟨le_rfl,zero_le_one⟩ hr hr.1).trans_eq (h.start q hq)

end
end Slices
end WTAP.BinaryEnvelope
