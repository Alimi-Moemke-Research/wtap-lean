module

public import Uniform.Frontier.Events
public import Uniform.Frontier.BinarySliced

@[expose] public section

/-! The numerical payload for one edge and visit consists of three nonnegative
integers with a common denominator. The first is the request for the schedule.
The others are the source and target potentials in the current activation slice. -/
namespace WTAP.Frontier.RowCalc
open WTAP.Time Trimming Turing.MultiTapeTM BinaryEnvelope

abbrev Data := List (List (ℕ × ℕ × ℕ))
abbrev entryEnc := encProd encNat (encProd encNat encNat)
abbrev dataEnc := encList (encList entryEnc)

def value (z : Data) (e i : ℕ) := (z.getD e []).getD i (0,0,0)

noncomputable section

def g : ℝ := 79553131 / 100000000
def μ : ℝ := 53222435 / 100000000
def k : ℝ := 5390383 / 100000000

def Degree (I : Input) : Prop :=
  ∀ v, (Finset.univ.filter fun e => (Raw.tree I).src e = v).card ≤ 2

def Correct (I : Input) (Y : ℝ → ℝ → ℝ) (P : Fin I.e → ℕ → ℝ → ℝ) (z : Data) : Prop :=
  ∀ e : Fin I.e, ∀ i : Fin I.N,
    let c := realCounts I e
    let d : ℝ := 100000000 * (table I).D
    let t := value z e.val i.val
    (t.1:ℝ) = d * c.request μ (P e) i.val ∧
    (t.2.1:ℝ) = d * Y (c.r i.val) (c.q i.val) ∧
    (t.2.2:ℝ) = d * Y (c.r i.val + c.a i.val) (c.q i.val)

def Valid (f : Context → Data) : Prop :=
  ∃ Y, Sliced.Certificate g μ k Y ∧ ∀ I : Input, Degree I →
    ∃ (s : Fin I.e → ℕ → Side g), ∃ P,
      Sliced.Rows (Events.pieceArms I) (realCounts I) μ k Y s P ∧
      Correct I Y P (f (context I.raw))

end
end WTAP.Frontier.RowCalc
