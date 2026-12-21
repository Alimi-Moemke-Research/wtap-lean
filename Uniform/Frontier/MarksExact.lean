module

public import Uniform.Frontier.Marks

@[expose] public section

/-!
For any positive boundary b, the total mass of the cells ending at
or before b telescopes to b. Applying this invariant to two consecutive
prefixes recovers the mass of each individual mark.
-/
namespace WTAP.Frontier.Marks
open Finset Trimming

private theorem prev_mem (s : List ℕ) (b : ℕ) :
    previous s b = 0 ∨ previous s b ∈ s ∧ previous s b < b := by
  let xs := 0 :: (s.filter fun a => decide (a < b))
  have h : previous s b ∈ xs := List.max_mem (l := xs) (by simp [xs])
  simpa only [xs,List.mem_cons,List.mem_filter,decide_eq_true_eq] using h

private theorem prev_lt (s : List ℕ) {b : ℕ} (h : 0 < b) : previous s b < b := by
  rcases prev_mem s b with h'|h'
  · exact h'.trans_lt h
  · exact h'.2

private theorem le_prev {s : List ℕ} {a b : ℕ} (ha : a ∈ s) (h : a < b) :
    a ≤ previous s b := by
  let xs := 0 :: (s.filter fun x => decide (x < b))
  have hh : a ∈ xs := by simp [xs,ha,h]
  exact (List.max_le_iff (l := xs) (by simp [xs])).mp le_rfl _ hh

theorem positive {z : Input} {c : Cell} (hc : c ∈ run z) : 0 < c.1 := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  exact Nat.sub_pos_of_lt (prev_lt _ (mem_bounds.mp hb).1)

theorem sum_width (z : Input) (t : ℕ) (ht : t = 0 ∨ t ∈ bounds z) :
    ∑ b ∈ (bounds z).toFinset with b ≤ t, width z b = t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rcases ht with rfl|ht
    · apply sum_eq_zero
      intro b hb
      obtain ⟨h,h'⟩ := mem_filter.mp hb
      exact False.elim ((mem_bounds.mp (List.mem_toFinset.mp h)).1.not_ge h')
    let p := previous (bounds z) t
    have hp : p < t := prev_lt _ (mem_bounds.mp ht).1
    have hd : p = 0 ∨ p ∈ bounds z := (prev_mem (bounds z) t).imp_right And.left
    have hm : t ∈ (bounds z).toFinset.filter (· ≤ t) :=
      mem_filter.mpr ⟨List.mem_toFinset.mpr ht,le_rfl⟩
    have he : ((bounds z).toFinset.filter (· ≤ t)).erase t =
        (bounds z).toFinset.filter (· ≤ p) := by
      ext b
      simp only [mem_erase,mem_filter,List.mem_toFinset]
      exact ⟨fun h => ⟨h.2.1,le_prev h.2.1 (lt_of_le_of_ne h.2.2 h.1)⟩,
        fun h => ⟨(h.2.trans_lt hp).ne,h.1,(h.2.trans_lt hp).le⟩⟩
    rw [← add_sum_erase _ _ hm,he,ih p hp hd]
    exact Nat.sub_add_cancel hp.le

theorem cumulative (z : Input) (t : ℕ) (ht : t = 0 ∨ t ∈ bounds z) :
    ((bounds z).map fun b => if b ≤ t then width z b else 0).sum = t := by
  rw [← List.sum_toFinset _ (show (bounds z).Nodup from List.nodup_dedup _),
    ← Finset.sum_filter]
  exact sum_width z t ht

theorem total {z : Input} (hz : Balanced z) : ((run z).map Prod.fst).sum = z.1 := by
  have ht : z.1 = 0 ∨ z.1 ∈ bounds z :=
    (Nat.eq_zero_or_pos z.1).imp_right fun h => mem_bounds.mpr ⟨h,Or.inl rfl⟩
  rw [run,List.map_map,← cumulative z z.1 ht]
  exact congrArg List.sum (List.map_congr_left fun b hb => (ite_eq_left (upper hz hb)).symm)

theorem before {z : Input} (i : ℕ) (hi : i < z.2.length) (j : ℕ)
    (hj : j ≤ (z.2.getD i []).length) :
    ((run z).map fun c => if c.2.getD i 0 < j then c.1 else 0).sum =
      cut (z.2.getD i []) j := by
  rw [List.getD_eq_getElem _ _ hi] at hj ⊢
  rw [run,List.map_map,← cumulative z _ (cut_mem (List.getElem_mem hi) j hj)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  rw [Function.comp_apply,cell,List.getD_eq_getElem _ _ (by simpa using hi),
    List.getElem_map]
  simp only [mark_lt _ (mem_bounds.mp hb).1 j hj]

/-- Every input row is recovered exactly, even beyond its last index
when reading missing entries as zero. -/
theorem marginal {z : Input} (hz : Balanced z) (i : ℕ) (hi : i < z.2.length) (j : ℕ) :
    ((run z).map fun c => if c.2.getD i 0 = j then c.1 else 0).sum =
      (z.2.getD i []).getD j 0 := by
  rcases lt_or_ge j (z.2.getD i []).length with hj|hj
  · apply Nat.add_left_cancel (n := cut (z.2.getD i []) j)
    rw [← cut_next,← before i hi (j+1) hj,← before i hi j hj.le,← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro c _
    split_ifs <;> omega
  · rw [List.getD_eq_default _ _ hj]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
    exact ite_eq_right ((valid hz hc i hi).trans_le hj).ne

#print axioms positive
#print axioms total
#print axioms marginal
end WTAP.Frontier.Marks
