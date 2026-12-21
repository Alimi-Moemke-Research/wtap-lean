module

public import Uniform.Frontier.RealQueryOrder

@[expose] public section

/-!
The binary LP query emitted by the machine has the physical row and
column order of the real schedule table. Reindexing preserves all budget
and demand data, as well as the matrix and common denominator.
-/
noncomputable section
namespace WTAP.Frontier.RealQuery
open WTAP.Time ScheduleData Trimming

variable (I : Input)

def rowLabel : Constraint I → ScheduleData.Constraint I :=
  Sum.map (realLabel I) id

def colLabel : Column I → ScheduleData.Column I :=
  Sum.map (Prod.map (realLabel I) id) id

theorem pieces_map : (pieces I).map (realLabel I) = ScheduleData.pieces I := by
  rw [pieces,ScheduleData.pieces,List.map_ofFn]
  exact realOrder_map I id

theorem rows_map : (rows I).map (rowLabel I) = ScheduleData.rows I := by
  rw [rows,ScheduleData.rows,← pieces_map]
  simp only [both,List.map_append,List.map_map]
  rfl

theorem columns_map : (columns I).map (colLabel I) = ScheduleData.columns I := by
  rw [columns,ScheduleData.columns,← pieces_map]
  simp only [both,List.map_append,List.map_map,List.product,List.flatMap_map,List.map_flatMap]
  rfl

private theorem encode_map {C R C' R' : Type} (cs : List C) (rs : List R)
    (f : C → C') (g : R → R') (A : Schedule.System C R) (B : Schedule.System C' R')
    (hd : B.den = A.den) (hr : ∀ r, B.rhs (g r) = A.rhs r)
    (he : ∀ c r, B.entry (f c) (g r) = A.entry c r) :
    Decision.encode (cs.map f) (rs.map g) B = Decision.encode cs rs A := by
  simp only [Decision.encode,List.length_map,List.map_map,Function.comp_def,hd,hr,he]

variable (m : Schedule.Mode (Fin I.e))

theorem supply_eq : ((table I).compile m).supply = ((realTable I).compile m).supply := by
  unfold Schedule.Raw.supply
  rw [← Equiv.sum_comp (realLabel I)]
  rfl

theorem need_eq (e : Fin I.e) (i : Fin I.N) :
    ((table I).compile m).need e i = ((realTable I).compile m).need e i := by
  simp only [Schedule.Raw.need,Schedule.Table.compile,realCounts_eq]
  rfl

section Indices
variable [DecidableEq (Piece I)] [DecidableEq (RealPiece I)]

theorem rhs_eq (r : Constraint I) :
    ((table I).compile m).system.rhs (rowLabel I r) = ((realTable I).compile m).system.rhs r := by
  cases r with
  | inl p => rfl
  | inr a =>
    change ((table I).compile m).supply - ((table I).compile m).need a.1 a.2 =
      ((realTable I).compile m).supply - ((realTable I).compile m).need a.1 a.2
    rw [supply_eq,need_eq]

theorem entry_eq (c : Column I) (r : Constraint I) :
    ((table I).compile m).system.entry (colLabel I c) (rowLabel I r) =
      ((realTable I).compile m).system.entry c r := by
  cases c <;> cases r
  · exact decide_eq_decide.mpr (realLabel I).injective.eq_iff
  all_goals rfl

theorem encode_eq :
    Decision.encode (ScheduleData.columns I) (ScheduleData.rows I) ((table I).compile m).system =
      Decision.encode (columns I) (rows I) ((realTable I).compile m).system := by
  rw [← columns_map,← rows_map]
  exact encode_map _ _ _ _ _ _ rfl (rhs_eq I m) (entry_eq I m)
end Indices

variable [DecidableEq (RealPiece I)]

theorem selected_spec {select : Context → Pricing} (h : select (context I.raw) = pricing I m) :
    ScheduleQuery.selected select I.raw =
      Decision.encode (columns I) (rows I) ((realTable I).compile m).system := by
  classical
  exact (ScheduleQuery.selected_spec I m h).trans (encode_eq I m)

theorem elementary_spec :
    ScheduleQuery.elementary I.raw =
      Decision.encode (columns I) (rows I) ((realTable I).compile .elementary).system :=
  selected_spec I .elementary rfl

theorem strong_spec : ScheduleQuery.strong I.raw =
    Decision.encode (columns I) (rows I)
      ((realTable I).compile (.strong ((realTable I).rows (Raw.tree I) (List.finRange I.e)))).system := by
  rw [← strongMode_eq]
  exact selected_spec I (Selection.strongMode I) (Selection.select_spec I)

#print axioms selected_spec
#print axioms elementary_spec
#print axioms strong_spec
end WTAP.Frontier.RealQuery
end
