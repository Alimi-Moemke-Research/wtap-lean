module

public import Uniform.Frontier.RealSchedulesCore
public import Uniform.Frontier.RealSchedulesRows
public import Uniform.Frontier.RealPrices
public import Uniform.Frontier.RealBranch

@[expose] public section


/-!
Paid schedules for both parameter choices, from WTAP.Schedules.
-/
open Finset
noncomputable section
namespace WTAP.Price

variable {n : ℕ} {E L : Type*} [Fintype E] [Fintype L]
    {D : Tree (Fin n) E} (A : Arms D L) (x : L → ℝ)

theorem schedule_counts (hx : ∀ l, 0 ≤ x l) (hr : Retained A)
    (c : E → Counts n) (hc : Aligned A x c) (μ k : ℝ) (hμ : 0 ≤ μ) (hk : 0 ≤ k)
    (P : E → ℕ → ℝ → ℝ)
    (hf : ∀ e (v : Fin n), Bonus (P e v.val) ((c e).q v.val))
    (hbranch : ∀ (v : Fin n) i e, D.src e = D.dst i → D.dst i ≠ v → P e v.val = P i v.val)
    (hbud : ∀ v : Fin n, flow D.src (fun e => P e v.val ((c e).q v.val)) v ≤ k) :
    ∃ w, Paid A x c μ k P w := by
  let a := fun e (v : Fin n) => (c e).a v.val
  let F := fun e (v : Fin n) => P e v.val
  have hfe (e : E) (v : Fin n) : oldMass A x e v ≤ (c e).q v.val := by
    by_cases h : Below D v (D.src e)
    · exact (old_eq_counts A x e v _ (hc.activation e) h).le
    · simpa [oldMass,h] using (c e).qn v.val v.isLt
  have hf' (e : E) (v : Fin n) : Bonus (F e v) (oldMass A x e v) :=
    ⟨(hf e v).zero, fun s hs h => (hf e v).nonneg s hs (h.trans (hfe e v)),
      fun s t hs ht h => (hf e v).super s t hs ht (h.trans (hfe e v))⟩
  have hb (v : Fin n) : flow D.src (fun e => F e v (oldMass A x e v)) v ≤ k :=
    le_trans (flow_mono D.src (fun e => (hf e v).mono (old_nonneg A x hx e v)
      (hfe e v) le_rfl) v) (hbud v)
  obtain ⟨w, hw, hw', he⟩ := schedule A x hx hr μ k hμ hk a hc.birth F hf' hbranch hb
  refine ⟨w, hw, hw', ?_⟩
  intro e
  apply suffix_tail _ _ _ hk
  intro v
  have heq (t : Fin n) := request_eq A x e t _ (hc.activation e) (hc.birth e) μ (P e)
    (hf e t).zero ((hf e t).nonneg _ ((c e).qn t.val t.isLt) le_rfl)
  simp only [heq,pad_val]
  exact he e v


theorem schedule_elem (hx : ∀ l, 0 ≤ x l) (hr : Retained A)
    (c : E → Counts n) (hc : Aligned A x c) :
    ∃ w, Paid A x c 0.646 0.05 (fun _ _ q => 0.05*q) w := by
  refine schedule_counts A x hx hr c hc _ _ (by norm_num) (by norm_num) _
    ?_ (fun _ _ _ _ _ => rfl) ?_
  · intro e v
    exact ⟨mul_zero _, fun _ hs _ => mul_nonneg (by norm_num) hs,
      fun s t _ _ _ => (mul_add _ s t).symm.le⟩
  · intro v
    have h := mul_le_mul_of_nonneg_left (entering_unit A x hx hr (fun e => (hc.unit e).le) v)
      (by norm_num : (0:ℝ) ≤ 0.05)
    rw [mul_one] at h
    have heq : flow D.src (fun e => (c e).q v.val) v =
        flow D.src (fun e => oldMass A x e v) v := by
      apply sum_congr rfl
      intro e _
      by_cases he : D.src e = v
      · have hb : Below D v (D.src e) := he.symm ▸ Below.self
        simp [he,old_eq_counts A x e v _ (hc.activation e) hb]
      · simp [he]
    rw [← heq] at h
    simpa [flow, mul_sum, mul_ite] using h

theorem schedule_strong (hx : ∀ l, 0 ≤ x l) (hr : Retained A)
    (c : E → Counts n) (hc : Aligned A x c)
    (t : E → ℕ → Branch.Row) (ht : Rows D c t) :
    ∃ w, Paid A x c Strong.μ Strong.k (fun e i => Branch.P (t e i)) w := by
  refine schedule_counts A x hx hr c hc _ _ (by norm_num [Strong.μ])
    (by norm_num [Strong.k]) _ ?_ ?_ ht.budget
  · intro e v
    exact ⟨Branch.P_zero _, fun s hs h => Branch.P_nonneg _ _ hs (h.trans (ht.domain e v)),
      fun s r hs hr h => Branch.P_super _ _ _ hs hr (h.trans (ht.domain e v))⟩
  · intro v i e h h'
    rw [ht.branch v i e h h']

omit [Fintype E] in
/-- Propagate each choice down its own branch by recursion towards the root. -/
theorem propagate (D : Tree (Fin n) E) (v : Fin n) (r : E → Branch.Row) :
    ∃ t : E → Branch.Row, (∀ e, D.src e = v → t e = r e) ∧
        (∀ i e, D.src e = D.dst i → D.dst i ≠ v → t e = t i) ∧
        (∀ e, ¬Below D v (D.src e) → t e = filler) := by
  classical
  let step (u : Fin n) (y : ∀ b, b < u → Branch.Row) : Branch.Row :=
    if h : ∃ e, D.dst e = u then
      if D.src h.choose = v then r h.choose else
        y (D.src h.choose) ((D.down _).trans_eq h.choose_spec)
    else filler
  let s := wellFounded_lt.fix (C := fun _ : Fin n => Branch.Row) step
  have he (e) : s (D.dst e) = if D.src e = v then r e else s (D.src e) := by
    have hex : ∃ i, D.dst i = D.dst e := ⟨e, rfl⟩
    have h : s (D.dst e) = step (D.dst e) (fun u _ => s u) :=
      wellFounded_lt.fix_eq (C := fun _ : Fin n => Branch.Row) step (D.dst e)
    simp only [step,dite_eq_left hex] at h
    rw [D.single hex.choose_spec] at h
    exact h
  have hs : ∀ u, ¬Below D v u → s u = filler := by
    intro u
    refine wellFounded_lt.induction (C := fun b => ¬Below D v b → s b = filler) u ?_
    intro b ih hb
    by_cases h : ∃ e, D.dst e = b
    · obtain ⟨e,rfl⟩ := h
      have h' : ¬Below D v (D.src e) := fun hp => hb (Below.down e hp)
      have hn : D.src e ≠ v := by
        intro hh
        exact h' (hh.symm ▸ Below.self)
      rw [he, ite_eq_right hn, ih _ (D.down e) h']
    · have ht : s b = step b (fun u _ => s u) :=
        wellFounded_lt.fix_eq (C := fun _ : Fin n => Branch.Row) step b
      simpa only [step,dite_eq_right h] using ht
  refine ⟨fun e => s (D.dst e), ?_, ?_, ?_⟩
  · intro e h
    dsimp only
    rw [he,ite_eq_left h]
  · intro i e h h'
    dsimp only
    rw [he e, h, ite_eq_right h']
  · intro e h
    have hn : D.src e ≠ v := by
      intro hh
      exact h (hh.symm ▸ Below.self)
    dsimp only
    rw [he,ite_eq_right hn,hs _ h]

open Branch

/-- The branching hypotheses come entirely from the activation paths.
Choose all profiles first, without reference to a later price vector. -/
theorem choose_rows (hx : ∀ l, 0 ≤ x l) (hr : Retained A)
    (c : E → Counts n) (hc : Aligned A x c) :
    ∃ t, Rows D c t ∧ Compatible D t := by
  classical
  let m := fun (v : Fin n) e => if D.src e = v then oldMass A x e v else 0
  have hn (v : Fin n) (e : E) : 0 ≤ m v e := by
    unfold m
    split
    · exact old_nonneg A x hx e v
    · exact le_rfl
  have hm (v : Fin n) : ∑ e, m v e ≤ 1 :=
    entering_unit A x hx hr (fun e => (hc.unit e).le) v
  choose r hchoose using (fun v => Branch.choose (m v) (hn v) (hm v))
  choose t hfirst hbranch hoff using (fun v => propagate D v (r v))
  have hdom (v u : Fin n) (h : Below D v u) :
      ∀ e, D.src e = u → oldMass A x e v ≤ Q (t v e) := by
    induction h with
    | self =>
      intro e he
      rw [hfirst v e he]
      simpa [m, he] using (hchoose v).valid e
    | down i hb ih =>
      intro e he
      have hne : D.dst i ≠ v := (hb.le.trans_lt (D.down i)).ne'
      rw [hbranch v i e he hne]
      exact (old_along A x hx hr v he hne).trans (ih i rfl)
  let T (e : E) (i : ℕ) := if hi : i < n then t ⟨i,hi⟩ e else filler
  have hT (e) (v : Fin n) : T e v.val = t v e := by simp [T]
  refine ⟨T, ⟨?_,?_,?_⟩,?_⟩
  · intro e v
    rw [hT]
    by_cases h : Below D v (D.src e)
    · rw [← old_eq_counts A x e v _ (hc.activation e) h]
      exact hdom v _ h e rfl
    · rw [hoff v e h, filler_Q]
      exact ((c e).qr _ v.isLt).trans
        ((le_add_of_nonneg_right ((c e).an _ v.isLt)).trans ((c e).cap _ v.isLt))
  · intro v i e he hne
    rw [hT, hT, hbranch v i e he hne]
  · intro v
    refine le_trans (le_of_eq ?_) (hchoose v).budget
    unfold flow
    apply sum_congr rfl
    intro e _
    by_cases he : D.src e = v
    · have hb : Below D v (D.src e) := he.symm ▸ Below.self
      simp only [m, he, ite_true, hT, hfirst v e he, old_eq_counts A x e v _ (hc.activation e) hb]
    · simp [he, m, P_zero]
  · intro v e f he hf hne
    rw [hT,hT,hfirst v e he,hfirst v f hf]
    exact (hchoose v).pairs _ _ hne

#print axioms choose_rows
#print axioms schedule_elem
#print axioms schedule_strong

end WTAP.Price
end
