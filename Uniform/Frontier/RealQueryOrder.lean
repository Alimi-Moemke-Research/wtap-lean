module

public import Uniform.Frontier.ScheduleQuerySolve
public import Uniform.Frontier.RealTrimMatchOrder

@[expose] public section


/-!
Physical LP indices for the real portions. Their order is induced by
the exact same list of integer labels that the machine emits. Changing
the index type preserves the counters used to choose the strong mode.
-/
noncomputable section
namespace WTAP.Frontier.RealQuery
open WTAP.Time ScheduleData Trimming Price

variable (I : Input)

abbrev Constraint := Schedule.Row (RealPiece I) (Fin I.e) I.N
abbrev Column := Schedule.Col (RealPiece I) (Fin I.e) I.N

def pieces := List.ofFn (realOrder I)
def rows : List (Constraint I) := both (pieces I) (requests I)
def columns : List (Column I) := both ((pieces I).product choices) (requests I)

theorem pieces_enum : (pieces I).Nodup ∧ ∀ p, p ∈ pieces I :=
  ⟨List.nodup_ofFn.mpr (realOrder I).injective,
   fun p => List.mem_ofFn.mpr ((realOrder I).surjective p)⟩

theorem rows_enum : (rows I).Nodup ∧ ∀ a, a ∈ rows I :=
  enumerate_both (pieces_enum I).1 (requests_enum I).1 (pieces_enum I).2 (requests_enum I).2

theorem columns_enum : (columns I).Nodup ∧ ∀ a, a ∈ columns I := by
  have all : ∀ c : Choice, c ∈ choices := by decide
  exact enumerate_both ((pieces_enum I).1.product (show choices.Nodup by decide))
    (requests_enum I).1 (fun a => List.mem_product.mpr ⟨(pieces_enum I).2 _,all _⟩)
    (requests_enum I).2

theorem strongMode_eq : Selection.strongMode I =
    .strong ((realTable I).rows (Raw.tree I) (List.finRange I.e)) := by
  unfold Selection.strongMode
  congr 1
  funext e i
  simp only [Schedule.Table.rows,Schedule.Table.route,Schedule.Table.fork,realCounts_eq]
  rfl

#print axioms rows_enum
#print axioms columns_enum
#print axioms strongMode_eq
end WTAP.Frontier.RealQuery
end
