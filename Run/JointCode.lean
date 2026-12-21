module

public import Run.JointMatrix

@[expose] public section

/-! Row-major encoding of the simultaneous allocation equations. Each index
uses a block tag followed by two coordinates. The one-coordinate blocks
have a dummy first coordinate. -/
namespace WTAP.Frontier.JointLP
open WTAP.Time Turing.MultiTapeTM ComputableInPolyTime

abbrev Idx := ℕ × ℕ × ℕ
abbrev idxEnc := encProd encUnary (encProd encUnary encUnary)

def rectangle (t m n : ℕ) : List Idx :=
  (List.range m).flatMap fun i => (List.range n).map fun j => (t,i,j)

def line (t n : ℕ) : List Idx := (List.range n).map fun j => (t,0,j)

def varList (m p e : ℕ) : List Idx :=
  rectangle 0 m p ++ (rectangle 1 m e ++ (rectangle 2 m e ++ (rectangle 3 m e ++
    (line 4 p ++ line 5 e))))
def equations (m p e : ℕ) : List Idx :=
  rectangle 0 m e ++ (rectangle 1 m e ++ (line 2 p ++ line 3 e))

def term (z : Data) (r : Idx) : ℕ :=
  let B := z.2.2.1.sum
  if decide (r.1 = 0) then B + z.2.1.getD r.2.1 0
  else if decide (r.1 = 1) then B
  else if decide (r.1 = 2) then z.2.2.1.getD r.2.2 0
  else z.2.2.2.1.getD r.2.2 0

def coeff (z : Data) (r u : Idx) : Bool :=
  if decide (r.1 = 0) then
    if decide (u.1 = 0) then
      decide (u.2.1 = r.2.1) && (z.2.2.2.2.1.getD u.2.2 []).getD r.2.2 false
    else (decide (u.1 = 1) || decide (u.1 = 2)) && decide (u.2 = r.2)
  else if decide (r.1 = 1) then
    (decide (u.1 = 2) || decide (u.1 = 3)) && decide (u.2 = r.2)
  else if decide (r.1 = 2) then
    (decide (u.1 = 0) || decide (u.1 = 4)) && decide (u.2.2 = r.2.2)
  else if decide (u.1 = 1) then
    decide (u.2.2 = r.2.2) && (z.2.2.2.2.2.getD u.2.1 []).getD r.2.2 false
  else decide (u.1 = 5) && decide (u.2.2 = r.2.2)

def query (z : Data) : Decision.Data :=
  let v := varList z.2.1.length z.2.2.1.length z.2.2.2.1.length
  let r := equations z.2.1.length z.2.2.1.length z.2.2.2.1.length
  (v.length,z.1,r.map (term z),r.map fun j => v.map (coeff z j))

def unpack (m p : ℕ) (u : List ℚ) : List (List ℚ) :=
  (List.range m).map fun i => (u.drop (i*p)).take p

def solve (z : Data) := unpack z.2.1.length z.2.2.1.length (Decision.solve (query z))

section Time
variable {α : Type} {src : α ↪ Tape} {m n p e : α → ℕ}

theorem rectangle_time (t : ℕ) (hm : ComputableInPolyTime m src encUnary)
    (hn : ComputableInPolyTime n src encUnary) :
    ComputableInPolyTime (fun z => rectangle t (m z) (n z)) src (encList idxEnc) := by
  have a := snd src encUnary
  exact flatMapWithInput (f := fun z i => (List.range (n z)).map fun j => (t,i,j)) (range.comp hm)
    (mapWithInput (f := fun z j => (t,z.2,j)) ((range.comp hn).comp (fst _ _))
      ((const t).prod ((a.comp (fst _ _)).prod (snd _ _))))

theorem line_time (t : ℕ) (hn : ComputableInPolyTime n src encUnary) :
    ComputableInPolyTime (fun z => line t (n z)) src (encList idxEnc) :=
  mapWithInput (f := fun _ j => (t,0,j)) (range.comp hn)
    ((const t).prod ((const 0).prod (snd _ _)))

theorem varList_time (hm : ComputableInPolyTime m src encUnary)
    (hp : ComputableInPolyTime p src encUnary) (he : ComputableInPolyTime e src encUnary) :
    ComputableInPolyTime (fun z => varList (m z) (p z) (e z)) src (encList idxEnc) :=
  listAppend' (rectangle_time 0 hm hp) (listAppend' (rectangle_time 1 hm he)
    (listAppend' (rectangle_time 2 hm he) (listAppend' (rectangle_time 3 hm he)
      (listAppend' (line_time 4 hp) (line_time 5 he)))))

theorem equations_time (hm : ComputableInPolyTime m src encUnary)
    (hp : ComputableInPolyTime p src encUnary) (he : ComputableInPolyTime e src encUnary) :
    ComputableInPolyTime (fun z => equations (m z) (p z) (e z)) src (encList idxEnc) :=
  listAppend' (rectangle_time 0 hm he) (listAppend' (rectangle_time 1 hm he)
    (listAppend' (line_time 2 hp) (line_time 3 he)))

theorem term_time : ComputableInPolyTime (fun z : Data × Idx => term z.1 z.2)
    (encProd dataEnc idxEnc) encNat := by
  have z := fst dataEnc idxEnc
  have r := snd dataEnc idxEnc
  have B := binary_sum.comp z.snd'.snd'.fst'
  exact (r.fst'.decide_eq' (const 0)).ite
    (binary_add' B (listGetDWithInput z.snd'.fst' r.snd'.fst' 0))
    ((r.fst'.decide_eq' (const 1)).ite B ((r.fst'.decide_eq' (const 2)).ite
      (listGetDWithInput z.snd'.snd'.fst' r.snd'.snd' 0)
      (listGetDWithInput z.snd'.snd'.snd'.fst' r.snd'.snd' 0)))

theorem coeff_time :
    ComputableInPolyTime (fun z : (Data × Idx) × Idx => coeff z.1.1 z.1.2 z.2)
    (encProd (encProd dataEnc idxEnc) idxEnc) encBool := by
  have z := (fst (encProd dataEnc idxEnc) idxEnc).fst'
  have r := (fst (encProd dataEnc idxEnc) idxEnc).snd'
  have u := snd (encProd dataEnc idxEnc) idxEnc
  have pair := u.snd'.decide_eq' r.snd'
  have second := u.snd'.snd'.decide_eq' r.snd'.snd'
  have P := listGetDWithInput (listGetDWithInput z.snd'.snd'.snd'.snd'.fst' u.snd'.snd' []) r.snd'.snd' false
  have M := listGetDWithInput (listGetDWithInput z.snd'.snd'.snd'.snd'.snd' u.snd'.fst' []) r.snd'.snd' false
  have tag := fun a b => bool_or.comp ((u.fst'.decide_eq' (const a)).prod (u.fst'.decide_eq' (const b)))
  exact (r.fst'.decide_eq' (const 0)).ite
    ((u.fst'.decide_eq' (const 0)).ite
      (bool_and.comp ((u.snd'.fst'.decide_eq' r.snd'.fst').prod P))
      (bool_and.comp ((tag 1 2).prod pair)))
    ((r.fst'.decide_eq' (const 1)).ite (bool_and.comp ((tag 2 3).prod pair))
      ((r.fst'.decide_eq' (const 2)).ite (bool_and.comp ((tag 0 4).prod second))
        ((u.fst'.decide_eq' (const 1)).ite (bool_and.comp (second.prod M))
          (bool_and.comp ((u.fst'.decide_eq' (const 5)).prod second)))))

theorem query_time : ComputableInPolyTime query dataEnc Decision.dataEnc := by
  have z := id' (encIn := dataEnc)
  have s := (length_list encNat).comp z.snd'.fst'
  have l := (length_list encNat).comp z.snd'.snd'.fst'
  have h := (length_list encNat).comp z.snd'.snd'.snd'.fst'
  have v := varList_time s l h
  have r := equations_time s l h
  have mat := mapWithInput (f := fun (x : Data) j =>
    (varList x.2.1.length x.2.2.1.length x.2.2.2.1.length).map (coeff x j)) r
    (mapWithInput (f := fun x j => coeff x.1 x.2 j) (v.comp (fst _ _)) coeff_time)
  exact ((length_list idxEnc).comp v).prod (z.fst'.prod ((mapWithInput (f := term) r term_time).prod mat))

theorem solve_time : ComputableInPolyTime solve dataEnc (encList (encList encRat)) := by
  have z := id' (encIn := dataEnc)
  have s := (length_list encNat).comp z.snd'.fst'
  have l := (length_list encNat).comp z.snd'.snd'.fst'
  have u := Decision.solve_time.comp query_time
  have k := l.comp (fst dataEnc encUnary)
  exact mapWithInput (f := fun (x : Data) i =>
    ((Decision.solve (query x)).drop (i*x.2.2.1.length)).take x.2.2.1.length)
    (range.comp s) (listTakeWithInput (listDropWithInput (u.comp (fst _ _))
      (unary_mul' (snd _ _) k)) k)
end Time
end WTAP.Frontier.JointLP
