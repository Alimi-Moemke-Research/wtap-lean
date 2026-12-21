module

public import Uniform.Frontier.AlternativeMatrix

@[expose] public section


/-!
Certificate system for a minimum cost cover. The coordinates in order are
the homogenizing scalar, the link vector, the covering slacks, the upper
bound slacks, the dual edge prices and the dual slacks.
-/
namespace WTAP.Frontier.CutLP
open WTAP.Time

abbrev Col (L E : Type) := Unit ⊕ L ⊕ E ⊕ L ⊕ E ⊕ L
abbrev Row (L E : Type) := E ⊕ L ⊕ L ⊕ Unit

variable {L E : Type}

def join {α : Type} (t : α) (x : L → α) (s : E → α) (u : L → α)
    (y : E → α) (v : L → α) : Col L E → α :=
  Sum.elim (fun _ => t) (Sum.elim x (Sum.elim s (Sum.elim u (Sum.elim y v))))

def unit : Col L E := .inl ()
def link (l : L) : Col L E := .inr (.inl l)
def price (e : E) : Col L E := .inr (.inr (.inr (.inr (.inl e))))

variable [DecidableEq L] [DecidableEq E]

def coeff (P : L → Finset E) (C : L → ℕ) (i : Col L E) : Row L E → ℤ
  | .inl e => join (-1) (fun l => if e ∈ P l then 1 else 0)
      (fun f => if f = e then -1 else 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) i
  | .inr (.inl l) => join (-1) (fun k => if k = l then 1 else 0) (fun _ => 0)
      (fun k => if k = l then 1 else 0) (fun _ => 0) (fun _ => 0) i
  | .inr (.inr (.inl l)) => join (-(C l : ℤ)) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun e => if e ∈ P l then 1 else 0) (fun k => if k = l then 1 else 0) i
  | .inr (.inr (.inr _)) => join 0 (fun k => (C k : ℤ)) (fun _ => 0)
      (fun _ => 0) (fun _ => -1) (fun _ => 0) i

end WTAP.Frontier.CutLP
