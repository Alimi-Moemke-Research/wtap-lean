module

public import Uniform.Frontier.First

@[expose] public section


/-!
Recover parents from directed edges in the stored order. At a missing
parent the walk stays put. The final source test will then return the
same default row as the recursive walk.
-/
namespace WTAP.Frontier.Selection
open WTAP.Time Trimming Schedule.Choice

def dest (x : Context) (e : ℕ) := (x.1.1.2.1.getD e (0,0)).2

def up (x : Context) (e : ℕ) :=
  first (edges x.1) (fun i => decide (dest x i = source x.1 e)) e

def step (x : Context) (v e : ℕ) :=
  if decide (source x.1 e = v) then e else up x e

theorem step_bound (x : Context) (v e : ℕ) : step x v e ≤ e + edges x.1 := by
  rw [step]
  split
  · exact Nat.le_add_right _ _
  · exact first_bound _ _ _

variable (I : Input) (e : Fin I.e)

theorem dest_eq : dest (context I.raw) e.val = ((Raw.tree I).dst e).val := by
  simp only [dest,context,Raw.prepare_spec,Raw.directed,Raw.tab_get]

theorem up_eq : up (context I.raw) e.val =
    ((Schedule.Choice.parent (Raw.tree I) (List.finRange I.e) e).1.map Fin.val).getD e.val := by
  have he : edges (context I.raw).1 = I.e := edges_eq I
  have hs : source (context I.raw).1 e.val = ((Raw.tree I).src e).val := source_eq I e
  rw [up,he,hs,Schedule.Choice.parent]
  apply first_spec
  intro i
  rw [dest_eq]
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,decide_eq_true_eq]; exact Fin.val_inj)

theorem step_eq (v : Raw.Vertices I) : step (context I.raw) v.val e.val =
    if (Raw.tree I).src e = v then e.val else
      ((Schedule.Choice.parent (Raw.tree I) (List.finRange I.e) e).1.map Fin.val).getD e.val := by
  have hs : source (context I.raw).1 e.val = ((Raw.tree I).src e).val := source_eq I e
  rw [step,up_eq,hs]
  by_cases h : (Raw.tree I).src e = v
  · simp [h]
  · have hn := mt Fin.ext h
    simp [h,hn]

#print axioms step_eq
end WTAP.Frontier.Selection
