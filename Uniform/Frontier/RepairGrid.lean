module

public import Uniform.Frontier.Repair

@[expose] public section

/-!
Repairing a portion uses only sums, differences and clipping.
Every rational intermediate therefore stays on the common input grid.
-/
namespace WTAP.Frontier.Repair
open WTAP.Time Compress

namespace Grid
variable {d : ℕ} {a b : ℚ}

theorem zero : Grid d 0 := ⟨0,by simp⟩

theorem add (ha : Grid d a) (hb : Grid d b) : Grid d (a + b) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  exact ⟨i+j,by rw [mul_add,hi,hj,Int.cast_add]⟩

theorem sub (ha : Grid d a) (hb : Grid d b) : Grid d (a - b) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  exact ⟨i-j,by rw [mul_sub,hi,hj,Int.cast_sub]⟩

theorem sum {xs : List ℚ} (h : OnGrid d xs) : Grid d xs.sum := by
  induction xs with
  | nil => exact zero
  | cons q qs ih =>
    rw [List.sum_cons]
    exact add (h _ List.mem_cons_self) (ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm)))

theorem massAt (ks : List Tape) {w : List ℚ} (hw : OnGrid d w) (k : Tape) :
    Grid d (Codec.massAt (ks,w) k) := by
  apply sum
  intro q hq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
  split
  · exact hw.entry i
  · exact zero
end Grid

theorem moves_grid {d : ℕ} (rs : List Tape) {a : Event} {t : Table}
    (ht : OnGrid d t.2) (ha : Grid d a.2.2) : OnGrid d (moves rs a t) := by
  intro q hq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
  rw [portion,min_def]
  split
  · exact ht.entry i
  rw [max_def]
  split
  · apply ha.sub
    apply Grid.sum
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    split
    · exact ht.entry j
    · exact Grid.zero
  · exact Grid.zero

theorem step_grid {d : ℕ} (rs : List Tape) {a : Event} {t : Table}
    (ht : OnGrid d t.2) (ha : Grid d a.2.2) : OnGrid d (step rs a t).2 := by
  have hu := moves_grid rs ht ha
  have hr : OnGrid d (rest t.2 (moves rs a t)) := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact Grid.sub (ht.entry i) (hu.entry i)
  intro q hq
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hq
  exact Grid.add (Grid.massAt _ hr _) (Grid.massAt _ hu _)

#print axioms step_grid
end WTAP.Frontier.Repair
