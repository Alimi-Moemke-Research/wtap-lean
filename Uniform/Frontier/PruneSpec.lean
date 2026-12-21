module

public import Uniform.Frontier.Prune

@[expose] public section

/-!
The deletion invariant. Every retained column already visited by the
scan is positive in every feasible solution on the current support.
A failed deletion remains impossible on each subsequent subset.
-/
namespace WTAP.Frontier.Prune
open WTAP.Time BinarySystem Decision Finset

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (cols : List I) (rows : List J) (A : Schedule.System I J)
    {oracle : Data → Bool} (hd : Decides oracle)
    (hc : cols.Nodup) (mc : ∀ i, i ∈ cols)
    (hr : rows.Nodup) (mr : ∀ j, j ∈ rows)

include hd hc mc hr mr

theorem test (S : Finset I) :
    oracle (query (encode cols rows A) (disabled cols S)) = true ↔ A.possible S := by
  obtain ⟨hn,hm⟩ := colsRows_enum cols rows hc mc hr mr
  rw [query_spec cols rows A hc,hd _ _ _ hc mc hn hm]
  exact exists_congr fun _ => A.restrict_iff

theorem scan_spec (hf : ∃ x, A.feasible x) (n : ℕ) (hn : n ≤ cols.length) :
    ∃ S, A.possible S ∧
      (∀ x, A.feasible x → pos x ⊆ S → ∀ i : Fin cols.length,
        i.val < n → cols.get i ∈ S → cols.get i ∈ pos x) ∧
      (step oracle (encode cols rows A))^[n] (0,List.replicate cols.length false) =
        (n,disabled cols S) := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := hf
    exact ⟨univ,⟨x,hx,subset_univ _⟩,by simp,by rw [disabled_all]; rfl⟩
  | succ n ih =>
    obtain ⟨S,hS,hpos,he⟩ := ih (by omega)
    let k : Fin cols.length := ⟨n,hn⟩
    let T := S.erase (cols.get k)
    rw [Function.iterate_succ_apply',he]
    have hm : (disabled cols S).set n true = disabled cols T := disabled_set cols hc S k
    have ht := test cols rows A hd hc mc hr mr T
    by_cases h : A.possible T
    · refine ⟨T,h,?_,?_⟩
      · intro x hx hsub i hi hit
        obtain ⟨hne,hiS⟩ := mem_erase.mp hit
        have hlt : i.val < n := by
          have hdiff : i.val ≠ n := fun e => hne (congrArg cols.get (Fin.ext e))
          omega
        exact hpos x hx (Subset.trans hsub (erase_subset _ _)) i hlt hiS
      · simp only [step,hm,ht.mpr h,ite_true]
    · refine ⟨S,hS,?_,?_⟩
      · intro x hx hsub i hi hiS
        by_cases hlt : i.val < n
        · exact hpos x hx hsub i hlt hiS
        have hik : i = k := Fin.ext (by change i.val = n; omega)
        rw [hik]
        by_contra hb
        exact h ⟨x,hx,fun j hj => mem_erase.mpr
          ⟨fun hje => hb (hje ▸ hj),hsub hj⟩⟩
      · simp only [step,hm,ht, h,ite_false]

theorem run_spec (hf : ∃ x, A.feasible x) :
    ∃ S, A.possible S ∧
      (∀ x, A.feasible x → pos x ⊆ S → ∀ i ∈ S, i ∈ pos x) ∧
      run oracle (encode cols rows A) = encode cols (colsRows rows cols) (A.restrict S) := by
  obtain ⟨S,hS,hpos,he⟩ := scan_spec cols rows A hd hc mc hr mr hf cols.length le_rfl
  refine ⟨S,hS,?_,?_⟩
  · intro x hx hsub i hi
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp (mc i)
    exact hpos x hx hsub k k.isLt hi
  · rw [run,show (encode cols rows A).1 = cols.length from rfl,he]
    exact query_spec cols rows A hc S

#print axioms run_spec
end WTAP.Frontier.Prune
