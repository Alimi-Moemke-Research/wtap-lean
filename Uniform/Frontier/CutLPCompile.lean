module

public import Uniform.Frontier.CutLP
public import Uniform.Frontier.HomCore
public import Uniform.Frontier.LPOrder

@[expose] public section


/-!
Serialize the primal and dual certificates from the edge-by-link incidence
matrix and the cleared binary costs. Only the two list lengths serve as
loop bounds. In particular, the costs are never expanded into unary.
-/
namespace WTAP.Frontier.CutLP
open WTAP.Time Turing.MultiTapeTM ComputableInPolyTime
open ScheduleData (both enumerate_both)

abbrev CostData := List Tape × List ℕ
abbrev costDataEnc := encProd Compress.keysEnc (encList encNat)

def cols (l e : ℕ) : List (Col (Fin l) (Fin e)) :=
  both [()] (both (List.finRange l) (both (List.finRange e)
    (both (List.finRange l) (both (List.finRange e) (List.finRange l)))))

def rows (l e : ℕ) : List (Row (Fin l) (Fin e)) :=
  both (List.finRange e) (both (List.finRange l) (both (List.finRange l) [()]))

private theorem enumSum {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup ∧ ∀ x, x ∈ xs) (hy : ys.Nodup ∧ ∀ y, y ∈ ys) :
    (both xs ys).Nodup ∧ ∀ z, z ∈ both xs ys :=
  enumerate_both hx.1 hy.1 hx.2 hy.2

theorem cols_enum (l e : ℕ) : (cols l e).Nodup ∧ ∀ i, i ∈ cols l e := by
  unfold cols
  repeat' first | apply enumSum | exact ⟨List.nodup_finRange _, List.mem_finRange⟩ | simp

theorem rows_enum (l e : ℕ) : (rows l e).Nodup ∧ ∀ j, j ∈ rows l e := by
  unfold rows
  repeat' first | apply enumSum | exact ⟨List.nodup_finRange _, List.mem_finRange⟩ | simp

theorem cols_prefix {l e : ℕ} (q : Col (Fin l) (Fin e) → ℚ) :
    ∃ tail, (cols l e).map q = q unit :: (List.ofFn (fun i => q (link i)) ++ tail) := by
  simp only [cols, both, List.map_append, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.map_ofFn, ← List.ofFn_eq_map]
  exact ⟨_,rfl⟩

def block (d : CostData) (t : ℤ) (x s u y v : ℕ → ℤ) : List ℤ :=
  t :: ((List.range d.2.length).map x ++ ((List.range d.1.length).map s ++
    ((List.range d.2.length).map u ++ ((List.range d.1.length).map y ++
      (List.range d.2.length).map v))))

def coverRow (d : CostData) (j : ℕ) : List ℤ :=
  block d (-1) (fun i => if (d.1.getD j []).getD i false then 1 else 0)
    (fun i => if decide (i = j) then -1 else 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)

def upperRow (d : CostData) (j : ℕ) : List ℤ :=
  block d (-1) (fun i => if decide (i = j) then 1 else 0) (fun _ => 0)
    (fun i => if decide (i = j) then 1 else 0) (fun _ => 0) (fun _ => 0)

def dualRow (d : CostData) (j : ℕ) : List ℤ :=
  block d (-(d.2.getD j 0 : ℤ)) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun i => if (d.1.getD i []).getD j false then 1 else 0)
    (fun i => if decide (i = j) then 1 else 0)

def gapRow (d : CostData) : List ℤ :=
  block d 0 (fun i => (d.2.getD i 0 : ℤ)) (fun _ => 0) (fun _ => 0)
    (fun _ => -1) (fun _ => 0)

def compile (d : CostData) : Hom.Data :=
  ((d.2.length + (d.1.length + (d.2.length + (d.1.length + d.2.length)))) + 1,
    (List.range d.1.length).map (coverRow d) ++
      ((List.range d.2.length).map (upperRow d) ++
        ((List.range d.2.length).map (dualRow d) ++ [gapRow d])))

private theorem block_time {γ : Type} {src : γ ↪ Tape} {d : γ → CostData} {t : γ → ℤ}
    {x s u y v : γ → ℕ → ℤ} (hd : ComputableInPolyTime d src costDataEnc)
    (ht : ComputableInPolyTime t src encIntBin)
    (hx : ComputableInPolyTime (fun z : γ × ℕ => x z.1 z.2) (encProd src encUnary) encIntBin)
    (hs : ComputableInPolyTime (fun z : γ × ℕ => s z.1 z.2) (encProd src encUnary) encIntBin)
    (hu : ComputableInPolyTime (fun z : γ × ℕ => u z.1 z.2) (encProd src encUnary) encIntBin)
    (hy : ComputableInPolyTime (fun z : γ × ℕ => y z.1 z.2) (encProd src encUnary) encIntBin)
    (hv : ComputableInPolyTime (fun z : γ × ℕ => v z.1 z.2) (encProd src encUnary) encIntBin) :
    ComputableInPolyTime (fun z => block (d z) (t z) (x z) (s z) (u z) (y z) (v z))
      src (encList encIntBin) := by
  have l := (length_list encNat).comp hd.snd'
  have e := (length_list Compress.keyEnc).comp hd.fst'
  exact (cons encIntBin).comp (ht.prod (listAppend' (listTabulate (g := x) l hx)
    (listAppend' (listTabulate (g := s) e hs) (listAppend' (listTabulate (g := u) l hu)
      (listAppend' (listTabulate (g := y) e hy) (listTabulate (g := v) l hv))))))

private theorem coverRow_time :
    ComputableInPolyTime (fun z : CostData × ℕ => coverRow z.1 z.2)
      (encProd costDataEnc encUnary) (encList encIntBin) := by
  have d := fst costDataEnc encUnary
  have j := snd costDataEnc encUnary
  have r := listGetDWithInput d.fst' j []
  unfold coverRow
  exact block_time d (const (-1))
    ((listGetDWithInput (r.comp (fst _ _)) (snd _ _) false).ite (const 1) (const 0))
    (((snd _ _).decide_eq' (j.comp (fst _ _))).ite (const (-1)) (const 0))
    (const 0) (const 0) (const 0)

private theorem upperRow_time :
    ComputableInPolyTime (fun z : CostData × ℕ => upperRow z.1 z.2)
      (encProd costDataEnc encUnary) (encList encIntBin) := by
  have j := snd costDataEnc encUnary
  have eq := (snd (encProd costDataEnc encUnary) encUnary).decide_eq' (j.comp (fst _ _))
  unfold upperRow
  exact block_time (fst _ _) (const (-1)) (eq.ite (const 1) (const 0))
    (const 0) (eq.ite (const 1) (const 0)) (const 0) (const 0)

private theorem dualRow_time :
    ComputableInPolyTime (fun z : CostData × ℕ => dualRow z.1 z.2)
      (encProd costDataEnc encUnary) (encList encIntBin) := by
  have d := fst costDataEnc encUnary
  have j := snd costDataEnc encUnary
  have i := snd (encProd costDataEnc encUnary) encUnary
  have r := listGetDWithInput (d.fst'.comp (fst _ _)) i []
  have c := intBin_natCast.comp (listGetDWithInput d.snd' j 0)
  unfold dualRow
  exact block_time d (intBin_neg.comp c) (const 0) (const 0) (const 0)
    ((listGetDWithInput r (j.comp (fst _ _)) false).ite (const 1) (const 0))
    ((i.decide_eq' (j.comp (fst _ _))).ite (const 1) (const 0))

private theorem gapRow_time :
    ComputableInPolyTime gapRow costDataEnc (encList encIntBin) := by
  have c := (fst costDataEnc encUnary).snd'
  unfold gapRow
  exact block_time id' (const 0) (intBin_natCast.comp (listGetDWithInput c (snd _ _) 0))
    (const 0) (const 0) (const (-1)) (const 0)

theorem compile_time : ComputableInPolyTime compile costDataEnc Hom.dataEnc := by
  have d := id' (encIn := costDataEnc)
  have l := (length_list encNat).comp d.snd'
  have e := (length_list Compress.keyEnc).comp d.fst'
  have n := unary_add' l (unary_add' e (unary_add' l (unary_add' e l)))
  exact (unary_succ.comp n).prod (listAppend' (listTabulate (g := coverRow) e coverRow_time)
    (listAppend' (listTabulate (g := upperRow) l upperRow_time)
      (listAppend' (listTabulate (g := dualRow) l dualRow_time)
        ((cons (encList encIntBin)).comp (gapRow_time.prod (const []))))))

private theorem map_range {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) :=
  Codec.tabulate (fun _ => rfl)

theorem compile_spec {l e : ℕ} (P : Fin l → Finset (Fin e)) (C : Fin l → ℕ) :
    compile (List.ofFn (fun j => List.ofFn fun i => decide (j ∈ P i)),List.ofFn C) =
      Hom.encode (cols l e) (rows l e) (coeff P C) := by
  apply Prod.ext
  · simp [compile,Hom.encode,cols,both]
  · simp only [compile,Hom.encode,rows,cols,both,List.map_append,
      List.map_cons,List.map_nil,List.nil_append,List.cons_append,List.map_ofFn,
      ← List.ofFn_eq_map,Function.comp_def,coeff,join,Sum.elim_inl,Sum.elim_inr,
      coverRow,upperRow,dualRow,gapRow,block,List.length_ofFn,map_range,
      Raw.tab_get,decide_eq_true_eq,Fin.val_inj]

#print axioms cols_enum
#print axioms rows_enum
#print axioms cols_prefix
#print axioms compile_time
#print axioms compile_spec
end WTAP.Frontier.CutLP
