module

public import Uniform.Frontier.ChoiceSpec
public import Uniform.Frontier.RealSchedulesRows
public import Uniform.Frontier.RealSchedulesCore
public import Uniform.Frontier.RealTable
public import Uniform.Frontier.RealBranch

@[expose] public section

/-!
Computing the branch rows before forming the schedule. The tests for
the unique heavy edge and its bin use only integer comparisons. Each
propagation follows the parent pointers for at most n steps.
-/
namespace WTAP.Time.Schedule

open Price Finset

namespace Choice

variable {E : Type}

theorem bin_spec {B x : ℕ} (hB : 0 < B) (t : ℝ) (hx : (B : ℝ)*t = x)
    (ht : 1/2 < t) (ht' : t ≤ 1) :
    let b := (bin B x).1
    (Branch.A b : ℝ) / 32 ≤ t ∧ t ≤ ((Branch.A b : ℝ)+1) / 32 := by
  have hp : (0:ℝ) < B := Nat.cast_pos.mpr hB
  have ans (j : Fin 16) : test B x j = true ↔
      (Branch.A j : ℝ) / 32 ≤ t ∧ t ≤ ((Branch.A j : ℝ)+1) / 32 := by
    have eq : test B x j = true ↔
        (Branch.A j:ℝ) * B ≤ 32*(x:ℝ) ∧ 32*(x:ℝ) ≤ ((Branch.A j:ℝ)+1)*B := by
      rw [test,decide_eq_true_eq]
      norm_cast
    rw [eq,← hx,← mul_assoc,mul_comm (32:ℝ) (B:ℝ),mul_assoc,mul_comm (B:ℝ) _,
      mul_le_mul_iff_left₀ hp,mul_le_mul_iff_left₀ hp]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  apply (ans _).mp
  obtain ⟨b,hb⟩ := Branch.heavy_bin t ht ht'
  have hex : ((List.finRange 16).find? (test B x)).isSome := List.find?_isSome.mpr
    ⟨b,by simp,(ans _).mpr hb⟩
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp hex
  simp only [bin,(scan_spec _ _).1,hi,Option.getD_some]
  exact List.find?_some hi

theorem pick_cost [DecidableEq E] (edges : List E) (B : ℕ) (m : E → ℕ) :
    (pick edges B m).2 ≤ edges.length + 16 := by
  have hi := (scan_spec (fun e => decide (B < 2*m e)) edges).2
  unfold pick
  dsimp only
  split
  · exact hi.trans (Nat.le_add_right _ _)
  · next i _ =>
    exact Nat.add_le_add hi (by simpa only [bin,List.length_finRange]
      using (scan_spec (test B (m i)) (List.finRange 16)).2)

open Branch

/-- The selected row assignment meets the exact simultaneous budget and
all compatibility equations, including when the heavy edge is unique. -/
theorem pick_spec [DecidableEq E] [Fintype E] {B : ℕ} (hB : 0 < B)
    {edges : List E} (he : ∀ e, e ∈ edges) {m : E → ℝ} (hm : ∀ i, 0 ≤ m i)
    (htot : ∑ i, m i ≤ 1) (w : E → ℕ) (hw : ∀ i, (B:ℝ) * m i = w i) :
    Chosen m (pick edges B w).1 := by
  have hp : (0:ℝ) < B := Nat.cast_pos.mpr hB
  let heavy (e : E) := decide (B < 2 * w e)
  have heq (e : E) : heavy e = true ↔ 1/2 < m e := by
    have a : heavy e = true ↔ (B:ℝ) < 2 * (w e:ℝ) := by
      rw [show heavy e = decide _ from rfl,decide_eq_true_eq]
      norm_cast
    rw [a,← hw,← mul_assoc,mul_comm (2:ℝ) (B:ℝ),mul_assoc]
    have : (B:ℝ) < (B:ℝ) * (2 * m e) ↔ 1 < 2 * m e := by
      have h3 : (B:ℝ) * 1 < (B:ℝ)*(2*m e) ↔ 1 < 2*m e := mul_lt_mul_iff_right₀ hp
      simpa only [mul_one] using h3
    rw [this]
    constructor <;> intro h <;> linarith
  unfold pick
  simp only [(scan_spec _ _).1]
  cases h : edges.find? heavy with
  | none =>
    have hn (i : E) : m i ≤ 1/2 := le_of_not_gt fun h' =>
      List.find?_eq_none.mp h _ (he i) ((heq _).mpr h')
    refine ⟨?_,?_,fun _ _ _ => rfl⟩
    · intro i
      change m i ≤ Q .base
      norm_num [Q,cap]
      linarith [hn i]
    · exact (sum_budget .base univ m hm 1 (by norm_num [K]) htot).trans base_limit
  | some i =>
    have hi := (heq i).mp (List.find?_some h)
    let s := (univ : Finset E).erase i
    have eq : m i + ∑ j ∈ s, m j = ∑ j, m j := add_sum_erase _ _ (mem_univ i)
    have hsum : ∑ j ∈ s, m j ≤ 1 - m i := by linarith only [htot,eq]
    have hi' : m i ≤ 1 := by
      have hh : 0 ≤ ∑ j ∈ s, m j := sum_nonneg (fun j _ => hm j)
      linarith only [hh, hsum]
    let b := (bin B (w i)).1
    obtain ⟨hlo,hhi⟩ := bin_spec hB _ (hw i) hi hi'
    have hlim : 1 - m i ≤ (↑(32-A b) : ℝ) / 32 := by
      rw [Nat.cast_sub (A_bounds b).2.le, Nat.cast_ofNat]
      unfold b
      linarith only [hlo]
    let t (j : E) : Branch.Row := if j = i then .heavy b else .light b
    have ti : t i = .heavy b := ite_eq_left rfl
    change Chosen m t
    refine ⟨?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        rw [ti]
        simpa [Q, cap,b] using hhi
      · have hmj : m j ≤ ∑ j ∈ s, m j :=
          single_le_sum (f := m) (fun j _ => hm j) (mem_erase.mpr ⟨hj, mem_univ j⟩)
        rw [show t j = .light b from ite_eq_right hj]
        exact hmj.trans (hsum.trans hlim)
    · have hL : ∑ j ∈ s, P (t j) (m j) ≤ P (.light b) (1 - m i) := by
        have hsum' := sum_budget (.light b) s m hm (1-m i) hlim hsum
        refine le_trans (le_of_eq ?_) hsum'
        apply sum_congr rfl
        intro j hj
        rw [show t j = .light b from ite_eq_right (mem_erase.mp hj).1]
      rw [← add_sum_erase _ _ (mem_univ i), ti]
      exact (add_le_add (le_refl _) hL).trans (coupled_limit b (m i) hlo hhi)
    · intro j l hne
      by_cases hj : j = i
      · subst j
        rw [ti, show t l = .light b from ite_eq_right (Ne.symm hne)]
        rfl
      · rw [show t j = .light b from ite_eq_right hj]
        by_cases hl : l = i
        · subst l
          rw [ti]
          rfl
        · rw [show t l = .light b from ite_eq_right hl]
          rfl


variable {n : ℕ} (D : Tree (Fin n) E) (edges : List E) (v : Fin n) (r : E → Branch.Row)

theorem parent_spec (e : E) :
    (parent D edges e).1 = edges.find? (fun i => decide (D.dst i = D.src e)) ∧
    (parent D edges e).2 ≤ edges.length := scan_spec _ _

theorem follow_cost (k : ℕ) (e : E) :
    (follow D edges v r k e).2 ≤ k * (edges.length+1) := by
  induction k generalizing e with
  | zero => simp [follow]
  | succ k ih =>
    rw [Nat.succ_mul,follow]
    have hn := (parent_spec D edges e).2
    split
    · simp only; omega
    · dsimp only
      split
      · simp only; omega
      · next i _ =>
        have hi := ih i
        simp only
        omega

theorem parent_ok (e i : E) (h : (parent D edges e).1 = some i) :
    D.dst i = D.src e := by
  rw [(parent_spec _ _ _).1] at h
  have he := List.find?_some h
  exact of_decide_eq_true he

theorem stable {k l : ℕ} (e : E) (hk : (D.src e).val < k) (hl : (D.src e).val < l) :
    (follow D edges v r k e).1 = (follow D edges v r l e).1 := by
  induction k generalizing e l with
  | zero => omega
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      simp only [follow]
      by_cases he : D.src e = v
      · simp [he]
      simp only [ite_eq_right he]
      cases hi : (parent D edges e).1 with
      | none => rfl
      | some i =>
        have hh : (D.src i).val < (D.src e).val := (D.down i).trans_eq (parent_ok D edges e i hi)
        exact ih i (by omega) (by omega)

theorem propagation (he : ∀ i, i ∈ edges) :
    let t := fun e => (follow D edges v r n e).1
    (∀ e, D.src e = v → t e = r e) ∧
    (∀ i e, D.src e = D.dst i → D.dst i ≠ v → t e = t i) ∧
    (∀ e, ¬Below D v (D.src e) → t e = filler) := by
  intro t
  have unfold_t (e : E) : t e = (follow D edges v r (n+1) e).1 :=
    stable D edges v r e (D.src e).isLt (by omega)
  refine ⟨?_,?_,?_⟩
  · intro e h
    rw [unfold_t,follow,ite_eq_left h]
  · intro i e h h'
    have hne : D.src e ≠ v := h.symm ▸ h'
    have hf : (parent D edges e).1 = some i := by
      have hh : (edges.find? (fun j => decide (D.dst j = D.src e))).isSome :=
        List.find?_isSome.mpr ⟨i,he i,decide_eq_true h.symm⟩
      rw [← (parent_spec D edges e).1] at hh
      obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp hh
      have hij := D.single ((parent_ok D edges e j hj).trans h)
      exact hij ▸ hj
    rw [unfold_t,follow,ite_eq_right hne]
    simp only [hf,t]
  · intro e hoff
    suffices ∀ k j, ¬Below D v (D.src j) → (follow D edges v r k j).1 = filler from this n e hoff
    intro k
    induction k with
    | zero => intro j _; rfl
    | succ k ih =>
      intro j hj
      have hne : D.src j ≠ v := fun h => hj (h.symm ▸ Below.self)
      rw [follow,ite_eq_right hne]
      dsimp only
      cases hi : (parent D edges j).1 with
      | none => rfl
      | some i =>
        exact ih i (fun hv => hj ((parent_ok D edges j i hi) ▸ Below.down i hv))

end Choice

namespace Table

variable {E L : Type} {n : ℕ} [Fintype L] [DecidableEq E] (T : Table L E n)
    (D : Tree (Fin n) E) (edges : List E)

theorem route_cost (v : Fin n) (e : E) :
    (T.route D edges v e).2 ≤ edges.length + 16 + n * (edges.length+1) :=
  Nat.add_le_add (Choice.pick_cost _ _ _) (Choice.follow_cost _ _ _ _ _ _)

/-- The total number of edge and bin probes needed to compute all rows.
The same outgoing and activation mass table is used for all probes. -/
theorem probes [Fintype E] (len : edges.length = Fintype.card E) :
    (∑ e, ∑ v, (T.route D edges v e).2) ≤
      Fintype.card E * (n * (Fintype.card E + 16 + n * (Fintype.card E+1))) := by
  let b := edges.length + 16 + n * (edges.length+1)
  have he (e : E) : (∑ v, (T.route D edges v e).2) ≤ n * b := by
    simpa only [card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin] using sum_le_card_nsmul univ
      (fun v => (T.route D edges v e).2) b (fun v _ => T.route_cost D edges v e)
  simpa only [card_univ,nsmul_eq_mul,Nat.cast_id,b,len] using sum_le_card_nsmul univ
    (fun e => ∑ v, (T.route D edges v e).2) (n*b) (fun e _ => he e)

open Geometry

variable [Fintype E] {D : Tree (Fin n) E} {A : Arms D L}
    {k : L → ℕ} {x : L → ℝ} {S : Table (Piece A k x) E n}

theorem Correct.rows (hs : Correct A k x S)
    (h : Cut (Geometry.path A) x) (hk : Function.Injective k) (ho : Ordered A k)
    (hedges : ∀ i, i ∈ edges) :
    Rows D (Geometry.counts A h hk) (S.rows D edges) ∧ Compatible D (S.rows D edges) := by
  let C := Geometry.counts A h hk
  let U := arms A k x
  let X : Piece A k x → ℝ := Trim.size
  have hx : ∀ p, 0 ≤ X p := fun p => (Trim.size_pos p).le
  have hr : Retained U := retained A h ho
  have hc : Aligned U X C := ⟨d_eq A h hk,a_le A h hk⟩
  let m := fun (v : Fin n) e => if D.src e = v then oldMass U X e v else 0
  have hn (v : Fin n) (e : E) : 0 ≤ m v e := by
    unfold m
    split
    · exact old_nonneg U X hx e v
    · exact le_rfl
  have hm (v : Fin n) : ∑ e, m v e ≤ 1 :=
    entering_unit U X hx hr (fun e => (hc.unit e).le) v
  let r (v : Fin n) := (S.fork D edges v).1
  have hchoose (v) : Branch.Chosen (m v) (r v) := by
    apply Choice.pick_spec S.positive hedges (hn v) (hm v)
    intro e
    unfold m
    by_cases he : D.src e = v
    · have hb : Below D v (D.src e) := he.symm ▸ Below.self
      rw [ite_eq_left he,ite_eq_left he,old_eq_counts U X e v _ (hc.activation e) hb]
      exact (hs.counters h hk e v).2.2
    · rw [ite_eq_right he,ite_eq_right he,mul_zero,Nat.cast_zero]
  let t (v : Fin n) (e : E) := (S.route D edges v e).1
  have hfirst (v : Fin n) : ∀ e, D.src e = v → t v e = r v e :=
    (Choice.propagation D edges v (r v) hedges).1
  have hbranch (v : Fin n) : ∀ i e, D.src e = D.dst i → D.dst i ≠ v → t v e = t v i :=
    (Choice.propagation D edges v (r v) hedges).2.1
  have hoff (v : Fin n) : ∀ e, ¬Below D v (D.src e) → t v e = filler :=
    (Choice.propagation D edges v (r v) hedges).2.2
  have hdom (v u : Fin n) (hb : Below D v u) :
      ∀ e, D.src e = u → oldMass U X e v ≤ Branch.Q (t v e) := by
    induction hb with
    | self =>
      intro e he
      rw [hfirst v e he]
      simpa [m, he] using (hchoose v).valid e
    | down i hb ih =>
      intro e he
      have hne : D.dst i ≠ v := (hb.le.trans_lt (D.down i)).ne'
      rw [hbranch v i e he hne]
      exact (old_along U X hx hr v he hne).trans (ih i rfl)
  have hT (e) (v : Fin n) : S.rows D edges e v.val = t v e := by simp [Table.rows,t]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro e v
    rw [hT]
    by_cases h' : Below D v (D.src e)
    · rw [← old_eq_counts U X e v _ (hc.activation e) h']
      exact hdom v _ h' e rfl
    · rw [hoff v e h', filler_Q]
      exact ((C e).qr _ v.isLt).trans
        ((le_add_of_nonneg_right ((C e).an _ v.isLt)).trans ((C e).cap _ v.isLt))
  · intro v i e he hne
    rw [hT, hT, hbranch v i e he hne]
  · intro v
    refine le_trans (le_of_eq ?_) (hchoose v).budget
    unfold flow
    apply sum_congr rfl
    intro e _
    by_cases he : D.src e = v
    · have hb : Below D v (D.src e) := he.symm ▸ Below.self
      simp only [m, he, ite_true, hT, hfirst v e he, old_eq_counts U X e v _ (hc.activation e) hb]
      rfl
    · simp [he, m, Branch.P_zero]
  · intro v e f he hf hne
    rw [hT,hT,hfirst v e he,hfirst v f hf]
    exact (hchoose v).pairs _ _ hne

#print axioms probes
#print axioms Correct.rows
end Table
end WTAP.Time.Schedule
