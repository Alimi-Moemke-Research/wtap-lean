module

public import Uniform.Frontier.RepairGrid

@[expose] public section

/-!
Cost of an entire list of repairs. The loop has an explicit size limit
on arbitrary bit inputs. For correctly represented laws this limit
follows from the common grid and the one-row growth bound.
-/
namespace WTAP.Frontier.Repair
open WTAP.Time Compress Turing.MultiTapeTM ComputableInPolyTime

abbrev eventsEnc := encList eventEnc

def cap (n k w : ℕ) := 2 * (n * (2*k+1)) + 1 + n * (2 * (3*(w+1)+3) + 1)

def weights (t : Table) (es : List Event) := t.2 ++ es.map fun a => a.2.2

def limit (t : Table) (es : List Event) :=
  cap (t.1.length + es.length) (keysEnc t.1).length (bits (weights t es))

def advance (rs : List Tape) (b : ℕ) (t : Table) (a : Event) :=
  let u := step rs a t
  if decide ((tableEnc u).length ≤ b) then u else t

def batch (rs : List Tape) (es : List Event) (t : Table) :=
  es.foldl (advance rs (limit t es)) t

theorem batch_grid {d : ℕ} (rs : List Tape) {es : List Event} {t : Table}
    (ht : OnGrid d t.2) (ha : ∀ a ∈ es, Grid d a.2.2) :
    OnGrid d (batch rs es t).2 := by
  apply List.foldlRecOn (motive := fun u : Table => OnGrid d u.2) _ _ ht
  intro u hu a hm
  unfold advance
  dsimp only
  split
  · exact step_grid _ hu (ha _ hm)
  · exact hu

theorem loop_size (rs : List Tape) (b : ℕ) (es : List Event) (t : Table) :
    (tableEnc (es.foldl (advance rs b) t)).length ≤ b + (tableEnc t).length := by
  induction es using List.reverseRecOn with
  | nil => exact Nat.le_add_left _ _
  | append_singleton xs a ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,advance]
    dsimp only
    split
    next h => exact (of_decide_eq_true h).trans (Nat.le_add_right _ _)
    · exact ih

#print axioms batch_grid
#print axioms loop_size
end WTAP.Frontier.Repair
