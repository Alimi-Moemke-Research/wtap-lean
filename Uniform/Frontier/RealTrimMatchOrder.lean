module

public import Uniform.Frontier.RealArms
public import Uniform.Frontier.RealGeometryCore
public import Uniform.Frontier.RealTrimTable
public import Uniform.Frontier.Counters

@[expose] public section


/-!
The actual row order induces an enumeration of real portions. Transporting
indices along this equivalence preserves the emitted parent array, all
rows of the materialized table and its three integer counters.
-/
noncomputable section
namespace WTAP.Frontier.Trimming
open WTAP.Time Raw

variable (I : Input)

abbrev RealPiece := Geometry.Piece (realArms I) (trimData I).key (fun l => (I.r l : ℝ))

def realLabel : RealPiece I ≃ Piece I :=
  ((realFits I).matches (realCut I)).choose

theorem realLabel_spec (p : RealPiece I) :
    (realLabel I p).1 = p.1 ∧ ((trimData I).d : ℝ) * p.2.val = (realLabel I p).2.val :=
  ((realFits I).matches (realCut I)).choose_spec p

def realTable : Schedule.Table (RealPiece I) (Fin I.e) I.N :=
  (trimData I).reindex (table I) (realLabel I)

def realOrder : Fin (Fintype.card (RealPiece I)) ≃ RealPiece I :=
  ((finCongr (Fintype.card_congr (realLabel I))).trans (order I)).trans (realLabel I).symm

private theorem tab_cast {n m : ℕ} (h : n = m) {α : Type} (f : Fin m → α) :
    (List.ofFn fun i => f (finCongr h i)) = List.ofFn f := by
  subst m
  rfl

theorem realOrder_map {α : Type} (f : Piece I → α) :
    (List.ofFn fun j => f (realLabel I (realOrder I j))) =
      List.ofFn fun j => f (order I j) := by
  simp only [realOrder,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact tab_cast (Fintype.card_congr (realLabel I)) (fun j => f (order I j))

theorem realParents : parents I.raw = Codec.parents (realOrder I) (fun p => p.1) := by
  rw [parents_spec,Codec.parents,Codec.parents,← realOrder_map I (fun p => p.1.val)]
  simp only [(realLabel_spec I _).1]

theorem realRows :
    materialize I.raw = ((realTable I).D,
      List.ofFn fun j => entry I (realLabel I (realOrder I j))) := by
  rw [materialize_spec,realOrder_map I (entry I)]
  rfl

theorem realCounts_eq (e : Fin I.e) (i : Fin I.N) :
    (realTable I).counts e i = (table I).counts e i := by
  unfold Schedule.Table.counts
  congr 1 <;> rw [← Equiv.sum_comp (realLabel I)] <;> rfl

theorem realCounters (e : Fin I.e) (i : Fin I.N) :
    ScheduleData.counts (materialize I.raw).2 e.val i.val =
      ScheduleData.triple ((realTable I).counts e i) := by
  rw [realCounts_eq]
  exact ScheduleData.counts_spec I e i

#print axioms realParents
#print axioms realRows
#print axioms realCounters
end WTAP.Frontier.Trimming
end
