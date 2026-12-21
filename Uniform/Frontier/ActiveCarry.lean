module

public import Uniform.Frontier.ActiveVectorTime

@[expose] public section

/-!
A size check on each update gives a uniform state-growth estimate on
arbitrary inputs. On valid inputs the current point is in the box and
the iteration's remaining precision bounds its encoding.
-/
namespace WTAP.Frontier.Active
open WTAP.Time Decomp Separator Turing.MultiTapeTM ComputableInPolyTime

abbrev State (α : Type) := Point × List α
abbrev stateEnc {α : Type} (enc : α ↪ Tape) := encProd vectorEnc (encList enc)

variable {α γ : Type} {src : γ ↪ Tape} (enc : α ↪ Tape)

def push (b : ℕ) (u : Point × α) (s : State α) : State α :=
  if decide ((encProd vectorEnc enc u).length ≤ b) then (u.1,u.2::s.2) else s

theorem push_spec {b : ℕ} (u : Point × α) (s : State α)
    (h : (encProd vectorEnc enc u).length ≤ b) :
    push enc b u s = (u.1,u.2::s.2) := by
  simp only [push,decide_eq_true h,ite_true]

theorem push_bound (b : ℕ) (u : Point × α) (s : State α) :
    (stateEnc enc (push enc b u s)).length ≤ (stateEnc enc s).length + (2*b+1) := by
  simp only [push,decide_eq_true_eq]
  split
  next h =>
    simp only [stateEnc,length_encProd,length_encList,List.map_cons,List.sum_cons] at h ⊢
    omega
  · omega

theorem push_time {b : γ → ℕ} {u : γ → Point × α} {s : γ → State α}
    (hb : ComputableInPolyTime b src encUnary)
    (hu : ComputableInPolyTime u src (encProd vectorEnc enc))
    (hs : ComputableInPolyTime s src (stateEnc enc)) :
    ComputableInPolyTime (fun z => push enc (b z) (u z) (s z)) src (stateEnc enc) := by
  have raw : ComputableInPolyTime (fun w => encProd vectorEnc enc w)
      (encProd vectorEnc enc) encBits := .of_eq fun _ => rfl
  have ok := unary_le.comp (((length encBool).comp (raw.comp hu)).prod hb)
  exact ok.ite (hu.fst'.prod ((cons enc).comp (hu.snd'.prod hs.snd'))) hs

def pointBits (m f : ℕ) := 2*(f+2)+1 + m*(2*(f+2)+1)

theorem pointBits_time {m f : γ → ℕ} (hm : ComputableInPolyTime m src encUnary)
    (hf : ComputableInPolyTime f src encUnary) :
    ComputableInPolyTime (fun z => pointBits (m z) (f z)) src encUnary := by
  have c := unary_add' (unary_mul' (const 2) (unary_add' hf (const 2))) (const 1)
  exact unary_add' c (unary_mul' hm c)

theorem int_bits {z : ℤ} {f : ℕ} (hz : z.natAbs ≤ 2^f) :
    (encIntBin z).length ≤ f+2 := by
  rw [length_encIntBin]
  have h := Nat.size_le_size hz
  rw [Nat.size_pow] at h
  omega

theorem point_bits {m f : ℕ} (z : ℤ) (g : Fin m → ℤ)
    (hz : z.natAbs ≤ 2^f) (hg : ∀ i, (g i).natAbs ≤ 2^f) :
    (vectorEnc (z,List.ofFn g)).length ≤ pointBits m f := by
  have h := length_encList_le encIntBin (List.ofFn g) (b := f+2)
    (by intro a ha; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha; exact int_bits (hg i))
  rw [List.length_ofFn] at h
  rw [vectorEnc,length_encProd]
  exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _ (int_bits hz))) h

variable {E L : Type} [Fintype L] [Fintype E] [DecidableEq E] [DecidableEq L]
  (P : L → Finset E) (lab : Fin (Fintype.card L) ≃ L)

omit [Fintype E] [DecidableEq L] in
theorem feasible_bits {P : L → Finset E} {x : Decomp.Data L}
    (hx : Cone P (real x)) {f : ℕ} (hb : (x none).toNat ≤ 2^f) :
    (vectorEnc (Separator.vec lab x)).length ≤ pointBits (Fintype.card L) f := by
  have h (i : Option L) : (x i).natAbs ≤ 2^f := by
    obtain ⟨h₁,h₂⟩ := data_bounds hx i
    omega
  exact point_bits _ _ (h none) (fun i => h (some (lab i)))

theorem row_bits (r : Row L E) :
    (vectorEnc (Separator.row P lab r)).length ≤
      pointBits (Fintype.card L) (Fintype.card E+1) := by
  refine point_bits _ _ ?_ ?_
  · apply le_trans _ (Nat.lt_two_pow_self (n := Fintype.card E+1)).le
    rcases r with (_|l)|l|e|B
    all_goals simp [evalZ]
    have := Finset.card_le_univ B.val
    omega
  · intro i
    have h := (coeffD_bound P r (lab i)).trans Nat.lt_two_pow_self.le
    unfold signed
    split <;> simpa using h

#print axioms row_bits
#print axioms push_time
end WTAP.Frontier.Active
