module

public import Uniform.Frontier.EventsCore

@[expose] public section

/-!
Each visit reads a subsequence of the original rational solution, so
the common denominator of that solution is valid throughout the visit.
These bounds hold for arbitrary tables and rational lists.
-/
namespace WTAP.Frontier.Events
open WTAP.Time Trimming

variable (x : Context) (xs : List ℚ) (i : ℕ)

theorem visit_length : (visit x xs i).length ≤ xs.length := by
  rw [visit,List.length_map]
  refine (List.length_filter_le _ _).trans ?_
  rw [queue,List.length_map,List.length_zip]
  exact min_le_right _ _

theorem visit_mem (a : Repair.Event) (ha : a ∈ visit x xs i) :
    a.1 < x.2.2.length ∧ a.2.2 ∈ xs := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  obtain ⟨⟨t,q⟩,ht,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hz).1
  obtain ⟨hm,hq⟩ := List.of_mem_zip ht
  refine ⟨?_,hq⟩
  obtain ⟨r,hr,hs⟩ := List.mem_flatMap.mp hm
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hs
  exact List.snd_lt_of_mem_zipIdx hr

theorem visit_grid {d : ℕ} (h : OnGrid d xs) :
    ∀ a ∈ visit x xs i, Repair.Grid d a.2.2 :=
  fun a ha => h _ (visit_mem x xs i a ha).2

#print axioms visit_length
#print axioms visit_grid
end WTAP.Frontier.Events
