module

public import Uniform.Frontier.RealDecompDirection
public import Uniform.Frontier.TCutAnswer

@[expose] public section

/-!
Input and output of the signed homogeneous separation machine. The
first coordinate is the coefficient of total mass. A box upper bound
has a negative coefficient on its link, whereas the homogeneous kernel
calculation only uses the absolute value of this coefficient.
-/
namespace WTAP.Frontier.Separator
open WTAP.Time Decomp Turing.MultiTapeTM

abbrev Vector := ℤ × List ℤ
abbrev Input := ℕ × List (List Bool) × List (List ℤ)
abbrev vectorEnc := encProd encIntBin (encList encIntBin)
abbrev inputEnc := encProd encUnary (encProd (encList Flow.maskEnc) (encList (encList encIntBin)))

variable {E L : Type} {n m : ℕ}

def vec (lab : Fin m ≃ L) (x : Data L) : Vector :=
  (x none,List.ofFn fun i => x (some (lab i)))

variable [DecidableEq E]

def encode (P : L → Finset E) (U : E → E → ℤ) (lab : Fin m ≃ L) (ed : Fin n ≃ E) : Input :=
  (n,List.ofFn fun i => Flow.mask ed.symm (P (lab i)),
    List.ofFn fun i => List.ofFn fun j => U (ed i) (ed j))

variable [DecidableEq L] (P : L → Finset E) (lab : Fin m ≃ L) (r : Row L E)

def signed (l : L) : ℤ :=
  match r with
  | .inr (.inl _) => -(coeffD P r l : ℤ)
  | _ => coeffD P r l

variable [Fintype L]

def row : Vector :=
  (evalZ P (fun i => if i.isNone then 1 else 0) r,
    List.ofFn fun i => signed P r (lab i))

theorem row_abs :
    (row P lab r).2.map Int.natAbs = List.ofFn fun i => coeffD P r (lab i) := by
  rw [row,List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply,signed]
  split <;> simp

def Valid (P : L → Finset E) (x : Data L) : Option (Row L E) → Prop
  | none => Cone P (real x)
  | some a => Decomp.row P a (real x) < 0

#print axioms row_abs
end WTAP.Frontier.Separator
