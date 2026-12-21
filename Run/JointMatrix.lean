module

public import Run.JointSpec

@[expose] public section

/-!
For each pair (i,j) of a parent and an edge write t for its uncovered
mass.  It must satisfy load + t ≥ wᵢ.  Write B for the sum of all fresh
budgets.  With bounded spending this is equivalent, for the minimal t, to
two equalities load + t + u = B + wᵢ and u + v = B with nonnegative
slack variables u,v.  This makes every matrix coefficient zero or one.
-/
namespace WTAP.Frontier.JointLP
open WTAP.Time Finset BinarySystem
open scoped Classical

abbrev Col (m p e : ℕ) := (Fin m × Fin p) ⊕ (Fin m × Fin e) ⊕ (Fin m × Fin e) ⊕
    (Fin m × Fin e) ⊕ Fin p ⊕ Fin e
abbrev Row (m p e : ℕ) := (Fin m × Fin e) ⊕ (Fin m × Fin e) ⊕ Fin p ⊕ Fin e

variable {m p e d : ℕ} (a : Fin m → ℕ) (b : Fin p → ℕ) (c : Fin e → ℕ)
    (P : Fin p → Finset (Fin e)) (M : Fin m → Finset (Fin e)) (hd : 0 < d)

def entry : Col m p e → Row m p e → Bool
  | .inl r, .inl s => decide (r.1 = s.1 ∧ s.2 ∈ P r.2)
  | .inr (.inl r), .inl s => decide (r = s)
  | .inr (.inr (.inl r)), .inl s => decide (r = s)
  | .inr (.inr (.inl r)), .inr (.inl s) => decide (r = s)
  | .inr (.inr (.inr (.inl r))), .inr (.inl s) => decide (r = s)
  | .inl r, .inr (.inr (.inl l)) => decide (r.2 = l)
  | .inr (.inr (.inr (.inr (.inl l)))), .inr (.inr (.inl l')) => decide (l = l')
  | .inr (.inl r), .inr (.inr (.inr j)) => decide (r.2 = j ∧ j ∈ M r.1)
  | .inr (.inr (.inr (.inr (.inr j)))), .inr (.inr (.inr j')) => decide (j = j')
  | _, _ => false

def rhs : Row m p e → ℕ
  | .inl s => (∑ l, b l) + a s.1
  | .inr (.inl _) => ∑ l, b l
  | .inr (.inr (.inl l)) => b l
  | .inr (.inr (.inr j)) => c j

def system (h : 0 < d) : Schedule.System (Col m p e) (Row m p e) :=
  ⟨entry P M, rhs a b c, d, h⟩

noncomputable section
variable (x : Col m p e → ℝ)

def Y (i : Fin m) (l : Fin p) := x (.inl (i,l))
def T (i : Fin m) (j : Fin e) := x (.inr (.inl (i,j)))
def U (i : Fin m) (j : Fin e) := x (.inr (.inr (.inl (i,j))))
def V (i : Fin m) (j : Fin e) := x (.inr (.inr (.inr (.inl (i,j)))))
def L (l : Fin p) := x (.inr (.inr (.inr (.inr (.inl l)))))
def E (j : Fin e) := x (.inr (.inr (.inr (.inr (.inr j)))))

def value : Row m p e → ℝ
  | .inl s => Local.load P (Y x s.1) s.2 + T x s.1 s.2 + U x s.1 s.2
  | .inr (.inl s) => U x s.1 s.2 + V x s.1 s.2
  | .inr (.inr (.inl l)) => (∑ i, Y x i l) + L x l
  | .inr (.inr (.inr j)) => (∑ i, if j ∈ M i then T x i j else 0) + E x j

theorem total_eq (h : 0 < d) (r : Row m p e) :
    total (system a b c P M h).mat x r = value P M x r := by
  rcases r with (⟨i,j⟩ | ⟨i,j⟩ | l | j)
  all_goals
    simp [total,Schedule.System.mat,system,entry,Fintype.sum_sum_type,value,Y,T,U,V,L,E,
      add_assoc]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [Local.load,Y,ite_and]
  · simp [Fintype.sum_prod_type]
  · simp [Fintype.sum_prod_type,ite_and]

variable {w : Fin m → ℝ} {β : Fin p → ℝ} {γ : Fin e → ℝ}
    (ha : ∀ i, (d:ℝ)*w i = a i) (hb : ∀ l, (d:ℝ)*β l = b l)
    (hc : ∀ j, (d:ℝ)*γ j = c j)

def target (w : Fin m → ℝ) (β : Fin p → ℝ) (γ : Fin e → ℝ) : Row m p e → ℝ
  | .inl s => (∑ l, β l) + w s.1
  | .inr (.inl _) => ∑ l, β l
  | .inr (.inr (.inl l)) => β l
  | .inr (.inr (.inr j)) => γ j

include ha hb hc in
theorem feasible_iff (h : 0 < d) :
    (system a b c P M h).feasible x ↔
    (∀ i, 0 ≤ x i) ∧ ∀ r, value P M x r = target w β γ r := by
  refine and_congr_right fun _ => forall_congr' fun r => ?_
  have eq : (rhs a b c r : ℝ) = d * target w β γ r := by
    rcases r with (s|s|l|j) <;> simp [rhs,target,mul_add,mul_sum,ha,hb,hc]
  rw [total_eq]
  change ((d:ℝ) * value P M x r = rhs a b c r) ↔ _
  rw [eq,mul_right_inj' (Nat.cast_pos.mpr h : (0:ℝ) < d).ne']

include ha hb hc in
theorem good_of_feasible (h : 0 < d) (hf : (system a b c P M h).feasible x) :
    Good P M w β γ (Y x) := by
  obtain ⟨hn,he⟩ := (feasible_iff a b c P M x ha hb hc h).mp hf
  refine ⟨fun i l => hn _, fun l => ?_, fun j => ?_⟩
  · have eq : (∑ i, Y x i l) + L x l = β l := he (.inr (.inr (.inl l)))
    exact (le_add_of_nonneg_right (show 0 ≤ L x l from hn _)).trans_eq eq
  · have eq : (∑ i, if j ∈ M i then T x i j else 0) + E x j = γ j :=
      he (.inr (.inr (.inr j)))
    refine le_trans (sum_le_sum ?_) ((le_add_of_nonneg_right (show 0 ≤ E x j from hn _)).trans_eq eq)
    intro i _
    split
    · have h₁ : Local.load P (Y x i) j + T x i j + U x i j = (∑ l, β l) + w i :=
        he (.inl (i,j))
      have h₂ : U x i j + V x i j = ∑ l, β l := he (.inr (.inl (i,j)))
      exact max_le (by linarith only [h₁,h₂,show 0 ≤ V x i j from hn _]) (hn _)
    · exact le_rfl

include ha hb hc in
theorem feasible_of_good (h : 0 < d) {y : Fin m → Fin p → ℝ} (hf : Good P M w β γ y) :
    ∃ z, (system a b c P M h).feasible z := by
  let t (i : Fin m) (j : Fin e) := max (w i - Local.load P (y i) j) 0
  let v (i : Fin m) (j : Fin e) := max (Local.load P (y i) j - w i) 0
  let B := ∑ l, β l
  let z : Col m p e → ℝ
    | .inl r => y r.1 r.2
    | .inr (.inl r) => t r.1 r.2
    | .inr (.inr (.inl r)) => B - v r.1 r.2
    | .inr (.inr (.inr (.inl r))) => v r.1 r.2
    | .inr (.inr (.inr (.inr (.inl l)))) => β l - ∑ i, y i l
    | .inr (.inr (.inr (.inr (.inr j)))) => γ j - ∑ i, if j ∈ M i then t i j else 0
  refine ⟨z,(feasible_iff a b c P M z ha hb hc h).mpr ⟨?_,?_⟩⟩
  · rintro (⟨i,l⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|l|j)
    · exact hf.1 i l
    · exact le_max_right _ _
    · change 0 ≤ B - v i j
      have hw : 0 ≤ w i := nonneg_of_mul_nonneg_right (by rw [ha]; positivity) (Nat.cast_pos.mpr h)
      have lo : 0 ≤ Local.load P (y i) j := sum_nonneg fun l _ => by split <;> simp [hf.1]
      refine sub_nonneg.mpr ((max_le (sub_le_self _ hw) lo).trans (sum_le_sum ?_))
      intro l _
      have hxl : y i l ≤ β l := (single_le_sum (f := fun s => y s l)
        (fun s _ => hf.1 s l) (mem_univ i)).trans (hf.2.1 l)
      split
      · exact hxl
      · exact (hf.1 i l).trans hxl
    · exact le_max_right _ _
    · exact sub_nonneg.mpr (hf.2.1 l)
    · exact sub_nonneg.mpr (hf.2.2 j)
  · rintro (⟨i,j⟩|⟨i,j⟩|l|j)
    · change Local.load P (y i) j + t i j + (B-v i j) = B+w i
      unfold t v
      rcases le_total (w i) (Local.load P (y i) j) with hle|hle
      · rw [max_eq_left (sub_nonneg.mpr hle),max_eq_right (sub_nonpos.mpr hle)]
        -- The slack here is the excess over the parent's mass.
        ring
      · rw [max_eq_right (sub_nonpos.mpr hle),max_eq_left (sub_nonneg.mpr hle)]
        ring
    · exact sub_add_cancel _ _
    · exact add_sub_cancel _ _
    · exact add_sub_cancel _ _
end
end WTAP.Frontier.JointLP
