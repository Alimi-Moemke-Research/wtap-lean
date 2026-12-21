module

public import Uniform.Frontier.Cleared
public import Run.RowsCore

@[expose] public section

/-!
The binary repair schedule uses the same four choices per piece and
the same complementary incidence matrix as the previous schedule.
Only the scale, the budgets and the requests on the right change.
The denominator cleared here will also pay for the potential evaluations.
-/
namespace WTAP.Frontier.Pay
open WTAP.Time Trimming ScheduleData RowCalc Turing.MultiTapeTM ComputableInPolyTime

abbrev Args := Context × Data
abbrev argsEnc := encProd contextEnc dataEnc

def budget (x : Context) := x.2.2.map fun p => 2 * 53222435 * p.2.1
def supply (x : Context) := (budget x).sum + 5390383 * x.2.1
def suffix (z : Args) (a : Address) :=
  ((List.range (vertices z.1)).map fun j =>
    if decide (a.2 ≤ j) then (value z.2 a.1 j).1 else 0).sum
def query (z : Args) : Decision.Data :=
  ((ScheduleQuery.dimensions z.1).1,100000000 * z.1.2.1,
    budget z.1 ++ (addresses z.1).map (fun a => supply z.1 - suffix z a),
    matrix z.1)

def clear (x : Context) (xs : List ℚ) : Allocation.Prepared :=
  (100000000 * x.2.1 * Codec.common xs,xs)

def prepare (x : Context) (t : Data) : Allocation.Prepared :=
  clear x (Decision.solve (query (x,t)))

theorem budget_time : ComputableInPolyTime budget contextEnc (encList encNat) :=
  (ComputableInPolyTime.map
    (binary_mul' (const (2*53222435)) (id' (encIn := rowEnc)).snd'.fst')).comp
    (id' (encIn := contextEnc)).snd'.snd'

theorem supply_time : ComputableInPolyTime supply contextEnc encNat :=
  binary_add' (binary_sum.comp budget_time)
    (binary_mul' (const 5390383) (id' (encIn := contextEnc)).snd'.fst')

theorem suffix_time : ComputableInPolyTime (fun z : Args × Address => suffix z.1 z.2)
    (encProd argsEnc addressEnc) encNat := by
  have v := vertices_time.comp (fst argsEnc addressEnc).fst'
  have p := fst (encProd argsEnc addressEnc) encUnary
  have j := snd (encProd argsEnc addressEnc) encUnary
  have h := unary_le.comp (p.snd'.snd'.prod j)
  have a := listGetDWithInput (listGetDWithInput p.fst'.snd' p.snd'.fst' []) j (0,0,0)
  exact binary_sum.comp (listTabulate (g := fun w : Args × Address => fun i =>
    if decide (w.2.2 ≤ i) then (value w.1.2 w.2.1 i).1 else 0) v
    (h.ite a.fst' (const 0)))

theorem query_time : ComputableInPolyTime query argsEnc Decision.dataEnc := by
  have x := fst contextEnc dataEnc
  have r := mapWithInput (f := fun z a => supply z.1 - suffix z a)
    (addresses_time.comp x)
    (binary_sub' (supply_time.comp (fst argsEnc addressEnc).fst') suffix_time)
  have rhs := (listAppend encNat).comp ((budget_time.comp x).prod r)
  exact (ScheduleQuery.dimensions_time.fst'.comp x).prod
    ((binary_mul' (const 100000000) x.snd'.fst').prod (rhs.prod (matrix_time.comp x)))

theorem prepare_time : ComputableInPolyTime (fun z : Context × Data => prepare z.1 z.2)
    (encProd contextEnc dataEnc) Allocation.preparedEnc := by
  have x := fst contextEnc dataEnc
  have w := Decision.solve_time.comp query_time
  exact (binary_mul' (binary_mul' (const 100000000) x.snd'.fst')
    (Codec.common_time.comp w)).prod w

noncomputable section
variable (I : Input)

abbrev Paid (P : Fin I.e → ℕ → ℝ → ℝ) (w : RealPiece I → Price.Choice → ℝ) :=
  Price.Paid (Allocation.arms I) Trim.size (realCounts I) μ k P w

structure Cleared (P : Fin I.e → ℕ → ℝ → ℝ) (z : Allocation.Prepared) : Prop where
  positive : 0 < z.1
  scale : 100000000 * (table I).D ∣ z.1
  allocation : ∃ q : RealQuery.Column I → ℚ,
    z.2 = (RealQuery.columns I).map q ∧ Paid I P (fun p c => (q (.inl (p,c)) : ℝ)) ∧
    ∀ j, (q j).den ∣ z.1

def arrays (t : Data) : Schedule.Raw (RealPiece I) (Fin I.e) I.N where
  stage := (realTable I).stage
  seg := (realTable I).seg
  D := 100000000 * (realTable I).D
  positive := Nat.mul_pos (by decide) (realTable I).positive
  bank p := 2 * 53222435 * (realTable I).weight p
  request e i := (value t e.val i.val).1
  tolerance := 5390383 * (realTable I).D

theorem encodes {Y P t} (hd : Correct I Y P t) :
    (arrays I t).Encodes (Geometry.plan (Raw.realArms I) (Raw.trimData I).key
      (fun l => (I.r l : ℝ))) Trim.size (realCounts I) μ k P := by
  have hs := realTable_correct I
  refine ⟨hs.stage,hs.seg,?_,fun e i => ?_,?_⟩
  · intro p
    simp only [arrays,μ,Nat.cast_mul,← hs.weight,Nat.cast_ofNat]
    ring
  · simp only [arrays,Nat.cast_mul,Nat.cast_ofNat]
    exact (hd e i).1.symm
  · simp only [arrays,k,Nat.cast_mul,Nat.cast_ofNat]
    ring

private theorem scale_eq : (context I.raw).2.1 = (realTable I).D := Selection.grid I

variable (t : Data)

theorem budget_spec : budget (context I.raw) = (RealQuery.pieces I).map (arrays I t).bank := by
  rw [budget,pieces_spec,← RealQuery.pieces_map,List.map_map,List.map_map]
  rfl

theorem supply_spec : supply (context I.raw) = (arrays I t).supply := by
  rw [supply,budget_spec I t,scale_eq,RealQuery.pieces,List.map_ofFn,List.sum_ofFn,
    Schedule.Raw.supply]
  exact congrArg (· + (arrays I t).tolerance)
    (Equiv.sum_comp (realOrder I) (arrays I t).bank)

theorem suffix_spec (a : Request I) :
    suffix (context I.raw,t) (point I a) = (arrays I t).need a.1 a.2 := by
  have hv : vertices (context I.raw,t).1 = I.N := vertices_spec I
  rw [suffix,hv,Schedule.Raw.need,Codec.tabulate (g := fun j : Fin I.N =>
      if a.2 ≤ j then (arrays I t).request a.1 j else 0)
    (fun j => by by_cases h : a.2.val ≤ j.val <;> simp [point,Fin.le_def,h,arrays]),List.sum_ofFn]

theorem query_spec [DecidableEq (RealPiece I)] :
    query (context I.raw,t) =
      Decision.encode (RealQuery.columns I) (RealQuery.rows I) (arrays I t).system := by
  rw [query,Decision.encode,ScheduleQuery.dimensions_spec,← RealQuery.columns_map,List.length_map,
    scale_eq,budget_spec I t,addresses_spec,supply_spec I t]
  have hmat : ((realTable I).compile .elementary).entry = (arrays I t).entry := by
    funext a b
    cases a <;> cases b <;> rfl
  have hm := congrArg (fun z : Decision.Data => z.2.2.2) (RealQuery.elementary_spec I)
  simp only [Decision.encode,Schedule.Raw.system,hmat] at hm
  change matrix (context I.raw) = _ at hm
  rw [hm]
  simp only [RealQuery.rows,both,List.map_append,List.map_map,Function.comp_def,suffix_spec,
    Schedule.Raw.system,Sum.elim_inl,Sum.elim_inr]
  rfl

theorem prepare_spec {Y P t} (hd : Correct I Y P t) (hw : ∃ w, Paid I P w) :
    Cleared I P (prepare (context I.raw) t) := by
  classical
  obtain ⟨w,hw⟩ := hw
  have h := encodes I hd
  obtain ⟨q,hq,hsol,_⟩ := Decision.solve_spec (RealQuery.columns I) (RealQuery.rows I)
    (arrays I t).system (RealQuery.columns_enum I).1 (RealQuery.columns_enum I).2
    (RealQuery.rows_enum I).1 (RealQuery.rows_enum I).2 ⟨_,h.feasible hw⟩
  rw [prepare,query_spec,hq,clear,scale_eq]
  exact ⟨Nat.mul_pos (arrays I t).positive (Codec.common_pos _),dvd_mul_right _ _,
    q,rfl,h.decode hw hsol,fun j => (Codec.common_dvd _ _).mp (dvd_mul_left _ _)
      _ (List.mem_map_of_mem ((RealQuery.columns_enum I).2 j))⟩

#print axioms prepare_time
#print axioms prepare_spec
end
end WTAP.Frontier.Pay
