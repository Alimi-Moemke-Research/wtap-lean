module

public import Uniform.Frontier.FlowCodec
public import Uniform.Frontier.Decision
public import Uniform.Frontier.BinaryShared

@[expose] public section

/-! A joint LP allocates unconditional purchase mass to each parent and fresh
link.  Its rows bound the total spending on each link and the remaining
miss probability on each edge. -/
namespace WTAP.Frontier.JointLP
open WTAP.Time Turing.MultiTapeTM

abbrev Data := ℕ × List ℕ × List ℕ × List ℕ × List Tape × List Tape
abbrev dataEnc := encProd encNat (encProd (encList encNat) (encProd (encList encNat)
    (encProd (encList encNat) (encProd Compress.keysEnc Compress.keysEnc))))

variable {m p e : ℕ}

def Good (P : Fin p → Finset (Fin e)) (M : Fin m → Finset (Fin e))
    (w : Fin m → ℝ) (β : Fin p → ℝ) (γ : Fin e → ℝ) (y : Fin m → Fin p → ℝ) : Prop :=
  (∀ i l, 0 ≤ y i l) ∧ (∀ l, ∑ i, y i l ≤ β l) ∧
    ∀ j, (∑ i, if j ∈ M i then max (w i - Local.load P (y i) j) 0 else 0) ≤ γ j

def bits (m p e : ℕ) := (m*p + (m*e + (m*e + (p + e))) + 1)^2

def pack (d : ℕ) (a : Fin m → ℕ) (b : Fin p → ℕ) (c : Fin e → ℕ)
    (P : Fin p → Finset (Fin e)) (M : Fin m → Finset (Fin e)) : Data :=
  (d,List.ofFn a,List.ofFn b,List.ofFn c,
    List.ofFn (fun l => Flow.mask (Equiv.refl _) (P l)),
    List.ofFn (fun i => Flow.mask (Equiv.refl _) (M i)))

def Solves (solve : Data → List (List ℚ)) : Prop :=
  ∀ {m p e d : ℕ} (a : Fin m → ℕ) (b : Fin p → ℕ) (c : Fin e → ℕ)
    (P : Fin p → Finset (Fin e)) (M : Fin m → Finset (Fin e)), 0 < d →
    ∀ {w : Fin m → ℝ} {β : Fin p → ℝ} {γ : Fin e → ℝ},
    (∀ i, (d:ℝ)*w i = a i) → (∀ l, (d:ℝ)*β l = b l) → (∀ j, (d:ℝ)*γ j = c j) →
    (∃ y, Good P M w β γ y) →
    ∃ q : Fin m → Fin p → ℚ,
      solve (pack d a b c P M) = List.ofFn (fun i => List.ofFn (q i)) ∧
      Good P M w β γ (fun i l => (q i l:ℝ)) ∧
      ∃ k : ℕ, 0 < k ∧ k ≤ 2^(bits m p e) ∧ ∀ i l, (q i l).den ∣ d*k

end WTAP.Frontier.JointLP
