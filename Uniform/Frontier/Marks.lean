module

public import Uniform.Frontier.BreaksTime

@[expose] public section

/-!
Refine all rows of an integer mark table at once. Each row partitions
the same mass. A cell ends at a distinct positive prefix sum, and
starts at the greatest smaller endpoint or zero. Counting strictly
smaller prefixes gives the zero-based index of the covering mark,
including when a row contains consecutive zero entries.
-/
namespace WTAP.Frontier.Marks

abbrev Input := ℕ × List (List ℕ)
abbrev Cell := ℕ × List ℕ

def Balanced (z : Input) : Prop := ∀ r ∈ z.2, r.sum = z.1

def cut (r : List ℕ) (i : ℕ) := (r.take i).sum

def ends (r : List ℕ) := (List.range r.length).map fun i => cut r (i+1)

def mark (r : List ℕ) (b : ℕ) :=
  ((ends r).filter fun a => decide (a < b)).length

/-- Include the full mass even if there are no rows. -/
def bounds (z : Input) :=
  ((z.1 :: z.2.flatMap ends).filter fun a => decide (0 < a)).dedup

def width (z : Input) (b : ℕ) := b - Trimming.previous (bounds z) b

def cell (z : Input) (b : ℕ) : Cell := (width z b,z.2.map fun r => mark r b)

def run (z : Input) := (bounds z).map (cell z)

theorem count (z : Input) : (run z).length ≤ 1 + (z.2.map List.length).sum := by
  rw [run,List.length_map]
  refine (List.dedup_sublist _).length_le.trans ((List.length_filter_le _ _).trans ?_)
  simp [List.length_flatMap,ends,Nat.add_comm]

theorem cut_mono (r : List ℕ) : Monotone (cut r) := by
  intro i j h
  have hh := (List.take_sublist i (r.take j)).sum_le_sum (fun a _ => Nat.zero_le a)
  simpa only [cut,List.take_take,min_eq_left h] using hh

theorem cut_full (r : List ℕ) {i : ℕ} (hi : r.length ≤ i) : cut r i = r.sum := by
  rw [cut,List.take_of_length_le hi]

theorem cut_next (r : List ℕ) (i : ℕ) :
    cut r (i+1) = cut r i + r.getD i 0 := by
  rcases lt_or_ge i r.length with h|h
  · rw [cut,List.take_succ_eq_append_getElem h,List.sum_append,List.getD_eq_getElem _ _ h]
    simp [cut]
  · rw [cut_full r (by omega : r.length ≤ i+1),cut_full r h,List.getD_eq_default _ _ h,
      Nat.add_zero]

/-- At a positive endpoint, the first j entries of a row cover the
point if and only if the selected mark is among those entries. -/
theorem mark_lt (r : List ℕ) {b : ℕ} (hb : 0 < b) (j : ℕ) (hj : j ≤ r.length) :
    mark r b < j ↔ b ≤ cut r j := by
  let f (n : ℕ) := (((List.range n).map fun i => cut r (i+1)).filter
    fun a => decide (a < b)).length
  have le (n : ℕ) : f n ≤ n := by
    refine (List.length_filter_le _ _).trans ?_
    simp
  suffices ∀ n j : ℕ, j ≤ n → (f n < j ↔ b ≤ cut r j) from this r.length j hj
  intro n
  induction n with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simp [cut,hb.ne']
  | succ n ih =>
    intro i hi
    have step : f (n+1) = f n + (if cut r (n+1) < b then 1 else 0) := by
      by_cases h : cut r (n+1) < b <;> simp [f,List.range_succ,h]
    rw [step]
    by_cases h : cut r (n+1) < b
    · have hnot := mt (ih n le_rfl).mp (not_le.mpr ((cut_mono r (Nat.le_succ n)).trans_lt h))
      have hi' := (cut_mono r hi).trans_lt h
      rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h,Nat.add_zero]
      rcases hi.eq_or_lt with rfl|hlt
      · exact iff_of_true (Nat.lt_succ_of_le (le n)) (le_of_not_gt h)
      · exact ih i (Nat.le_of_lt_succ hlt)

theorem mem_bounds {z : Input} {b : ℕ} :
    b ∈ bounds z ↔ 0 < b ∧ (b = z.1 ∨ ∃ r ∈ z.2, b ∈ ends r) := by
  simp [bounds,List.mem_flatMap,and_comm]

theorem cut_mem {z : Input} {r : List ℕ} (hr : r ∈ z.2) (j : ℕ) (hj : j ≤ r.length) :
    cut r j = 0 ∨ cut r j ∈ bounds z := by
  rcases j with _|i
  · left; simp [cut]
  rcases Nat.eq_zero_or_pos (cut r (i+1)) with h|h
  · exact Or.inl h
  exact Or.inr (mem_bounds.mpr ⟨h,Or.inr ⟨r,hr,List.mem_map.mpr
    ⟨i,List.mem_range.mpr hj,rfl⟩⟩⟩)

theorem upper {z : Input} (hz : Balanced z) {b : ℕ} (hb : b ∈ bounds z) : b ≤ z.1 := by
  rcases (mem_bounds.mp hb).2 with rfl|⟨r,hr,h⟩
  · exact le_rfl
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  rw [← hz r hr,← cut_full r le_rfl]
  exact cut_mono r (List.mem_range.mp hi)

theorem length {z : Input} {c : Cell} (hc : c ∈ run z) : c.2.length = z.2.length := by
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hc
  exact List.length_map _

theorem valid {z : Input} (hz : Balanced z) {c : Cell} (hc : c ∈ run z) (i : ℕ)
    (hi : i < z.2.length) : c.2.getD i 0 < (z.2.getD i []).length := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  rw [List.getD_eq_getElem _ _ hi,cell,List.getD_eq_getElem _ _ (by simpa using hi),
    List.getElem_map]
  apply (mark_lt _ (mem_bounds.mp hb).1 _ le_rfl).mpr
  rw [cut_full _ le_rfl,hz _ (List.getElem_mem hi)]
  exact upper hz hb

#print axioms count
#print axioms valid
end WTAP.Frontier.Marks
