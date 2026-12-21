module

public import Uniform.Frontier.Marks

@[expose] public section

/-!
Each positive entry creates at most one new boundary. Every nonempty
partition of a positive mass has the same final boundary, so each
additional row contributes at most its number of positive entries
minus one. This saving is needed when summing over old atoms.
-/
namespace WTAP.Frontier.Marks
open Finset

def support (r : List ℕ) := r.countP (fun n => decide (0 < n))

theorem support_ofFn {m : ℕ} (f : Fin m → ℕ) :
    support (List.ofFn f) = (univ.filter fun i => 0 < f i).card := by
  simp [support,List.countP_ofFn]

private def right (r : List ℕ) := (ends r).toFinset.erase 0

private theorem right_card (r : List ℕ) : (right r).card ≤ support r := by
  let S := univ.filter (fun i : Fin r.length => 0 < r.get i)
  have he : S.card = support r := by rw [← support_ofFn r.get,List.ofFn_get]
  rw [← he]
  let f (i : Fin r.length) := cut r (i.val+1)
  refine (card_le_card (show right r ⊆ S.image f from ?_)).trans card_image_le
  intro b hb
  obtain ⟨hne,hr⟩ := mem_erase.mp hb
  have hp := Nat.pos_of_ne_zero hne
  obtain ⟨i,hi,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
  have hi' : i+1 ≤ r.length := List.mem_range.mp hi
  have hm := (mark_lt r hp _ hi').mpr he.ge
  have hl : mark r b < r.length := hm.trans_le hi'
  have hend : cut r (mark r b+1) = b := le_antisymm
    ((cut_mono r (Nat.succ_le_succ (Nat.le_of_lt_succ hm))).trans_eq he)
    ((mark_lt r hp _ hl).mp (Nat.lt_succ_self _))
  have hs : cut r (mark r b) < b := lt_of_not_ge
    fun h => (lt_irrefl _) ((mark_lt r hp _ hl.le).mpr h)
  refine mem_image.mpr ⟨⟨_,hl⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,hend⟩
  change 0 < r[mark r b]
  rw [cut_next,List.getD_eq_getElem _ _ hl] at hend
  omega

private theorem full_mem {r : List ℕ} (h : 0 < r.sum) : r.sum ∈ right r := by
  have hn : 0 < r.length := by
    cases r with
    | nil => simp at h
    | cons => simp
  refine mem_erase.mpr ⟨h.ne',List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨r.length-1,List.mem_range.mpr (by omega),?_⟩)⟩
  exact cut_full r (by omega)

theorem support_pos {r : List ℕ} (h : 0 < r.sum) : 0 < support r :=
  (card_pos.mpr ⟨_,full_mem h⟩).trans_le (right_card r)

theorem zero {z : Input} (hz : Balanced z) (h : z.1 = 0) : run z = [] := by
  have he : bounds z = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b hb
    exact (mem_bounds.mp hb).1.not_ge ((upper hz hb).trans_eq h)
  rw [run,he,List.map_nil]

theorem sparse {z : Input} (hz : Balanced z) :
    (run z).length ≤ (if 0 < z.1 then 1 else 0) + (z.2.map fun r => support r - 1).sum := by
  rcases Nat.eq_zero_or_pos z.1 with h|h
  · rw [zero hz h]; exact Nat.zero_le _
  rw [ite_eq_left h,run,List.length_map,Nat.add_comm]
  let inner (r : List ℕ) := ((right r).erase z.1).toList
  have hs : bounds z ⊆ z.1 :: z.2.flatMap inner := by
    intro b hb
    obtain ⟨hp,he⟩ := mem_bounds.mp hb
    apply List.mem_cons.mpr
    by_cases h' : b = z.1
    · exact Or.inl h'
    obtain ⟨r,hr,hb'⟩ := he.resolve_left h'
    exact Or.inr (List.mem_flatMap.mpr ⟨r,hr,mem_toList.mpr
      (mem_erase.mpr ⟨h',mem_erase.mpr ⟨hp.ne',List.mem_toFinset.mpr hb'⟩⟩)⟩)
  refine ((show (bounds z).Nodup from List.nodup_dedup _).length_le_of_subset hs).trans ?_
  rw [List.length_cons,List.length_flatMap]
  apply Nat.add_le_add_right
  apply List.sum_le_sum
  intro r hr
  have hmem : z.1 ∈ right r := by
    rw [← hz r hr]
    exact full_mem ((hz r hr).symm ▸ h)
  unfold inner
  rw [length_toList,card_erase_of_mem hmem]
  exact Nat.sub_le_sub_right (right_card r) _

#print axioms sparse
end WTAP.Frontier.Marks
