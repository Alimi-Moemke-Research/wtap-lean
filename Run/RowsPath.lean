module

public import Run.RowsFork

@[expose] public section

/-! The bounded parent walk recovers the first edge below a visit.
If the visit does not lie on this branch the padded full-domain row
is returned. -/
noncomputable section
namespace WTAP.Frontier.RowCalc
open WTAP.Time ScheduleData Trimming Price Schedule.Choice
open BinaryEnvelope

variable (t : Slices) (I : Input) (v : Raw.Vertices I)

abbrev code (e : Fin I.e) (i : ℕ) := route t (context I.raw) i e.val
abbrev atFork (e : Fin I.e) := fork t (context I.raw) v.val e.val

private def walk (e : Fin I.e) (n : ℕ) :=
  resolve t (context I.raw) v.val ((Selection.step (context I.raw) v.val)^[n] e.val)

private theorem next (e : Fin I.e) (hn : (Raw.tree I).src e ≠ v) (i : Fin I.e) (k : ℕ)
    (hi : (parent (Raw.tree I) (List.finRange I.e) e).1 = some i) :
    walk t I v e (k+1) = walk t I v i k := by
  have he := Selection.step_eq I e v
  rw [ite_eq_right hn,hi] at he
  rw [walk,Function.iterate_succ_apply,he]
  rfl

private theorem fixed (e : Fin I.e) (h : Selection.step (context I.raw) v.val e.val = e.val)
    (k : ℕ) :
    walk t I v e k = resolve t (context I.raw) v.val e.val := by
  rw [walk,Function.iterate_fixed h]

private theorem at_source (e : Fin I.e) (h : (Raw.tree I).src e = v) (k : ℕ) :
    walk t I v e k = atFork t I v e := by
  have hs : source (context I.raw).1 e.val = v.val := (source_eq I e).trans (congrArg Fin.val h)
  rw [fixed t I v e (by rw [Selection.step_eq,ite_eq_left h])]
  simp only [resolve,hs,decide_true,ite_true,atFork]

private theorem stable (e : Fin I.e) (k l : ℕ) (hk : ((Raw.tree I).src e).val < k)
    (hl : ((Raw.tree I).src e).val < l) : walk t I v e k = walk t I v e l := by
  induction k generalizing e l with
  | zero => omega
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      by_cases h : (Raw.tree I).src e = v
      · rw [at_source t I v e h,at_source t I v e h]
      cases hi : (parent (Raw.tree I) (List.finRange I.e) e).1 with
      | none =>
        have hf : Selection.step (context I.raw) v.val e.val = e.val := by
          rw [Selection.step_eq,ite_eq_right h,hi]
          rfl
        rw [fixed t I v e hf,fixed t I v e hf]
      | some i =>
        have hlt : ((Raw.tree I).src i).val < ((Raw.tree I).src e).val :=
          ((Raw.tree I).down i).trans_eq (parent_ok _ _ e i hi)
        rw [next t I v e h i k hi,next t I v e h i l hi]
        exact ih i l (by omega) (by omega)

private theorem start (e : Fin I.e) : code t I e v.val = walk t I v e (I.N-1) := by
  rw [code,route,vertices_spec]
  rfl

theorem code_first (e : Fin I.e) (h : (Raw.tree I).src e = v) :
    code t I e v.val = atFork t I v e :=
  (start t I v e).trans (at_source t I v e h _)

theorem code_along (i e : Fin I.e) (he : (Raw.tree I).src e = (Raw.tree I).dst i)
    (hne : (Raw.tree I).dst i ≠ v) : code t I e v.val = code t I i v.val := by
  have hn : (Raw.tree I).src e ≠ v := he.symm ▸ hne
  have hh : (parent (Raw.tree I) (List.finRange I.e) e).1 = some i := by
    have hu : ((List.finRange I.e).find? fun j =>
        decide ((Raw.tree I).dst j = (Raw.tree I).src e)).isSome :=
      List.find?_isSome.mpr ⟨i,by simp,decide_eq_true he.symm⟩
    rw [← (parent_spec _ _ _).1] at hu
    obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp hu
    have hji := (Raw.tree I).single ((parent_ok _ _ e j hj).trans he)
    exact hji ▸ hj
  have hl : ((Raw.tree I).src e).val < ((Raw.tree I).dst e).val := (Raw.tree I).down e
  have hd : ((Raw.tree I).dst e).val < I.N := ((Raw.tree I).dst e).isLt
  have hl' : ((Raw.tree I).src i).val < ((Raw.tree I).src e).val :=
    ((Raw.tree I).down i).trans_eq he.symm
  rw [start t I v e,start t I v i,
    stable t I v e (I.N-1) (I.N+1) (by omega) (by omega),next t I v e hn i I.N hh]
  exact stable t I v i _ _ (by omega) (by omega)

theorem code_off (e : Fin I.e) (h : ¬Below (Raw.tree I) v ((Raw.tree I).src e)) :
    code t I e v.val = fallback t := by
  rw [start t I v e]
  suffices ∀ k j, ¬Below (Raw.tree I) v ((Raw.tree I).src j) →
      walk t I v j k = fallback t from this _ e h
  intro k
  induction k with
  | zero =>
    intro i hi
    have hn : (Raw.tree I).src i ≠ v := fun h' => hi (h'.symm ▸ Below.self)
    have hs : source (context I.raw).1 i.val = ((Raw.tree I).src i).val := source_eq I i
    simp [walk,resolve,hs,mt Fin.ext hn]
  | succ k ih =>
    intro i hi
    have hn : (Raw.tree I).src i ≠ v := fun h' => hi (h'.symm ▸ Below.self)
    cases hj : (parent (Raw.tree I) (List.finRange I.e) i).1 with
    | none =>
      have hf : Selection.step (context I.raw) v.val i.val = i.val := by
        rw [Selection.step_eq,ite_eq_right hn,hj]
        rfl
      have hs : source (context I.raw).1 i.val = ((Raw.tree I).src i).val := source_eq I i
      rw [fixed t I v i hf]
      simp [resolve,hs,mt Fin.ext hn]
    | some j =>
      rw [next t I v i hn j _ hj]
      exact ih j (fun hv => hi ((parent_ok _ _ i j hj) ▸ Below.down j hv))

/-- The computed price is constant along each used arm. -/
theorem code_used {n : ℕ} {L E : Type} [Fintype E] {D : Tree (Fin n) E}
    (A : Arms D L) (r : E → ℕ → Key)
    (along : ∀ (u : Fin n) i e, D.src e = D.dst i → D.dst i ≠ u → r e u.val = r i u.val)
    (l : L) (j : Bool) {e : E} (h : A.w l j e ≠ 0) :
    ∃ i, D.src i = A.birth l ∧ A.w l j i ≠ 0 ∧ r e (A.birth l).val = r i (A.birth l).val := by
  classical
  suffices ∀ u, ∀ b, D.src b = u → A.w l j b ≠ 0 →
      ∃ i, D.src i = A.birth l ∧ A.w l j i ≠ 0 ∧ r b (A.birth l).val = r i (A.birth l).val
      from this _ e rfl h
  intro u
  refine wellFounded_lt.induction (C := fun z => ∀ b, D.src b = z → A.w l j b ≠ 0 →
      ∃ i, D.src i = A.birth l ∧ A.w l j i ≠ 0 ∧ r b (A.birth l).val = r i (A.birth l).val) u ?_
  intro z ih b hb hn
  by_cases hv : A.birth l = z
  · exact ⟨b,hb.trans hv.symm,hn,rfl⟩
  have how : 0 < flow D.src (A.w l j) z := by
    have hsum := Finset.single_le_sum (f := fun a => if D.src a = z then A.w l j a else 0)
      (fun a _ => by split; exact A.w_nonneg _ _ _; exact le_rfl) (Finset.mem_univ b)
    simp only [hb,ite_true] at hsum
    exact ((A.w_nonneg _ _ _).lt_of_ne (Ne.symm hn)).trans_le hsum
  have hin : 0 < flow D.dst (A.w l j) z := by
    have hf := A.path l j z
    rw [ite_eq_right hv] at hf
    split at hf <;> linarith
  have hx : ∃ f, D.dst f = z := by
    by_contra! h'
    simp [flow,h'] at hin
  obtain ⟨f,hf⟩ := hx
  rw [entering _ _ hf] at hin
  obtain ⟨i,hi,hu,hr⟩ := ih _ ((D.down f).trans_eq hf) f rfl hin.ne'
  exact ⟨i,hi,hu,(along _ f b (hb.trans hf.symm) (fun h => hv (h.symm.trans hf))).trans hr⟩

end WTAP.Frontier.RowCalc
end
