module

public import Uniform.Frontier.EventsRows

@[expose] public section

/-!
Physical visits enumerate the scheduled pairs in LP order. Two distinct
options can yield identical repair triples, for example on empty arms.
We prove uniqueness and completeness before projection to triples and
preserve every occurrence in the machine list.
-/
noncomputable section
namespace WTAP.Frontier.Events
open WTAP.Time ScheduleData Trimming Price

variable (I : Input)

abbrev Pair := RealPiece I × Choice

def pairs : List (Pair I) := (RealQuery.pieces I).product choices

def order (i : ℕ) : List (Pair I) :=
  (pairs I).filter fun a => decide (((plan I).atTime a.1 a.2).val = i)

def ticket (a : Pair I) : Ticket :=
  (index I a.1,((plan I).atTime a.1 a.2).val,mask (outLab I.e) ((plan I).seg a.1 a.2))

def event (w : RealPiece I → Choice → ℚ) (a : Pair I) : Repair.Event :=
  (index I a.1,mask (outLab I.e) ((plan I).seg a.1 a.2),w a.1 a.2)

theorem pairs_enum : (pairs I).Nodup ∧ ∀ a, a ∈ pairs I := by
  have all : ∀ c : Choice, c ∈ choices := by decide
  exact ⟨(RealQuery.pieces_enum I).1.product (show choices.Nodup by decide),
    fun a => List.mem_product.mpr ⟨(RealQuery.pieces_enum I).2 _,all _⟩⟩

theorem order_spec (i : ℕ) :
    (order I i).Nodup ∧ ∀ a, a ∈ order I i ↔ a ∈ (plan I).events i := by
  refine ⟨(pairs_enum I).1.filter _,?_⟩
  intro a
  simp [order,(pairs_enum I).2,Exec.Options.events]

theorem order_eq [DecidableEq (RealPiece I)] (i : ℕ) :
    (order I i).toFinset = (plan I).events i := by
  ext a
  exact List.mem_toFinset.trans ((order_spec I i).2 a)

theorem tickets_spec : tickets (context I.raw) = (pairs I).map (ticket I) := by
  rw [tickets,indexed_spec,List.flatMap_map,pairs,List.product,List.map_flatMap]
  apply List.flatMap_congr
  intro p _
  simp only [row,slots_spec,List.map_map]
  apply List.map_inj_left.mpr
  intro c _
  simp only [Function.comp_apply,realSlot]
  rfl

private theorem attach_zip {α : Type} (as : List α) (t : α → Ticket)
    (w : α → ℚ) (ys : List ℚ) :
    ((as.map t).zip (as.map w ++ ys)).map attach = as.map fun a => attach (t a,w a) := by
  induction as with
  | nil => simp
  | cons a as ih => simp [ih]

theorem queue_spec (q : RealQuery.Column I → ℚ) :
    queue (context I.raw) ((RealQuery.columns I).map q) =
      (pairs I).map fun a => (((plan I).atTime a.1 a.2).val,
        event I (fun p c => q (.inl (p,c))) a) := by
  rw [queue,tickets_spec,RealQuery.columns,both,List.map_append,List.map_map]
  exact attach_zip (pairs I) (ticket I) (fun a => q (.inl a)) _

theorem visit_spec (q : RealQuery.Column I → ℚ) (i : ℕ) :
    visit (context I.raw) ((RealQuery.columns I).map q) i =
      (order I i).map (event I (fun p c => q (.inl (p,c)))) := by
  rw [visit,queue_spec,List.filter_map,List.map_map]
  rfl

#print axioms order_spec
#print axioms queue_spec
#print axioms visit_spec
end WTAP.Frontier.Events
end
