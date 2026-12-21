module

public import Uniform.Frontier.SeparatorCore
public import Uniform.Frontier.Codec
public import Uniform.Frontier.RealDecompFace

@[expose] public section

/-! Exact arithmetic on homogeneous vectors and signed halfspaces. -/
namespace WTAP.Frontier.Active
open WTAP.Time Decomp Separator Turing.MultiTapeTM ComputableInPolyTime
open Cslib.LinearAlgebra

abbrev Point := Separator.Vector
abbrev Oracle := Separator.Input × Point → Option Point
abbrev Fast (run : Oracle) := ComputableInPolyTime run
  (encProd inputEnc vectorEnc) (encSilentOption vectorEnc)
abbrev rowsEnc := encList vectorEnc

def linear (x y : Point) (b a : ℤ) : Point :=
  (b*x.1 - a*y.1,(List.range x.2.length).map fun i =>
    b*x.2.getD i 0 - a*y.2.getD i 0)

def dot (x r : Point) : ℤ :=
  r.1*x.1 + ((List.range x.2.length).map fun i => r.2.getD i 0 * x.2.getD i 0).sum

def matrix (m : ℕ) (rows : List Point) : RatTable :=
  ⟨rows.length,m,rows.map fun r => r.2.map fun t => (t.natAbs : ℚ)⟩

def tangent (m : ℕ) (rows : List Point) : Point :=
  (0,(List.range m).map fun i => (kernel (matrix m rows)).getD i 0)

def select (x : Point) : Tape := x.2.map fun t => decide (0 < t)

def indicator (S : Tape) : Point := (1,S.map fun t => if t then 1 else 0)

def mask {m : ℕ} {L : Type} [DecidableEq L] (lab : Fin m ≃ L) (S : Finset L) : Tape :=
  List.ofFn fun i => decide (lab i ∈ S)

variable {E L : Type} [Fintype L] [Fintype E] [DecidableEq E] [DecidableEq L]
  (P : L → Finset E) (lab : Fin (Fintype.card L) ≃ L)

omit [Fintype E] [DecidableEq E] [DecidableEq L] in
theorem linear_spec (x y : Decomp.Data L) (b a : ℤ) :
    linear (Separator.vec lab x) (Separator.vec lab y) b a = Separator.vec lab (Decomp.next x y b a) := by
  simp only [linear,Separator.vec,List.length_ofFn,Decomp.next,Prod.mk.injEq,true_and]
  apply Codec.tabulate
  intro i
  simp

omit [Fintype E] in
theorem dot_spec (x : Decomp.Data L) (r : Row L E) :
    dot (Separator.vec lab x) (Separator.row P lab r) = evalZ P x r := by
  have hh : (List.range (Separator.vec lab x).2.length).map (fun i =>
      (Separator.row P lab r).2.getD i 0 * (Separator.vec lab x).2.getD i 0) =
      List.ofFn fun i => signed P r (lab i) * x (some (lab i)) := by
    rw [Separator.vec]
    simp only [List.length_ofFn]
    apply Codec.tabulate
    intro i
    simp [Separator.row]
  rw [dot,hh,List.sum_ofFn,lab.sum_comp (fun l => signed P r l * x (some l))]
  rcases r with (_|l)|l|e|B <;>
    simp [Separator.row,Separator.vec,signed,evalZ,coeffD,ite_mul,neg_mul,sub_eq_neg_add,add_comm]
  ring

omit [Fintype E] in
theorem matrix_spec (R : List (Row L E)) :
    matrix (Fintype.card L) (R.map (fun r => Separator.row P lab r)) = activeMatrix lab P R := by
  simp only [matrix,List.length_map,List.map_map,Function.comp_def,activeMatrix]
  congr 1
  apply List.map_congr_left
  intro r _
  rw [show (fun t : ℤ => (t.natAbs : ℚ)) = ((fun n : ℕ => (n : ℚ)) ∘ Int.natAbs) from rfl,
    ← List.map_map,row_abs,List.map_ofFn]
  rfl

omit [Fintype E] in
theorem tangent_spec (R : List (Row L E)) :
    tangent (Fintype.card L) (R.map (fun r => Separator.row P lab r)) = Separator.vec lab (dir lab P R) := by
  rw [tangent,matrix_spec]
  refine Prod.ext rfl (Codec.tabulate ?_)
  intro i
  simp only [dir,lab.symm_apply_apply]
  rfl

omit [Fintype E] [DecidableEq E] in
theorem select_spec (x : Decomp.Data L) :
    select (Separator.vec lab x) = mask lab (vertex x) := by
  simp [select,mask,vertex,Separator.vec,List.map_ofFn,Function.comp_def]

omit [Fintype E] [DecidableEq E] in
theorem indicator_spec (S : Finset L) : indicator (mask lab S) = Separator.vec lab (atom S) := by
  simp [indicator,mask,atom,Separator.vec,List.map_ofFn,Function.comp_def]

#print axioms dot_spec
#print axioms tangent_spec
end WTAP.Frontier.Active
