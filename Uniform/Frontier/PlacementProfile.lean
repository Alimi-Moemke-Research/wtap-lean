module

public import Uniform.Frontier.PlacementAssign

@[expose] public section

/-!
Sorting the 24 marks establishes the order needed by the assignment.
The same matrix works for both priority orders and all monotone tests.
-/
namespace WTAP.Frontier.Placement
open Finset WTAP.Orders

noncomputable def value (t : Branch.Row) (i : Bin) := Branch.w t i.val

def schedule (t : Branch.Row) := bins (Branch.profile t)

theorem sorted (t : Branch.Row) :
    (schedule t).Pairwise (fun i j => value t i ≤ value t j) := by
  have h := List.pairwise_mergeSort (le := shorter (Branch.profile t))
    (by intro i j k; simp only [shorter,decide_eq_true_eq]; exact le_trans)
    (by intro i j; simp only [shorter,Bool.or_eq_true,decide_eq_true_eq]; exact le_total _ _)
    (List.finRange 24)
  refine h.imp ?_
  intro i j hij
  unfold value Branch.w
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast of_decide_eq_true hij

theorem cover (t : Branch.Row) : (schedule t).toFinset = univ := by
  ext
  simp [schedule,bins]

theorem nodup (t : Branch.Row) : (schedule t).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange 24)

variable {n d : ℕ} {k l : Fin n → ℕ}

def input (d : ℕ) (a k l : Fin n → ℕ) (t : Branch.Row) : Data :=
  (d,List.ofFn a,List.ofFn k,List.ofFn l,Branch.profile t)

def numerators (d : ℕ) (a k l : Fin n → ℕ) (t : Branch.Row) (o : Fin n) (j : Bin) :=
  (column (schedule t) (state d (List.ofFn a) k l) j.val).getD o.val 0

def rows (q : Fin n → Bin → ℕ) := List.ofFn fun o => List.ofFn (q o)

theorem run_eq (d : ℕ) (a k l : Fin n → ℕ) (t : Branch.Row) :
    run (input d a k l t) = rows (numerators d a k l t) := by
  rw [run,dispatch_spec _ _ (profile_mem t),pack,rows]
  change ((List.range (List.ofFn a).length).map _) = _
  rw [List.length_ofFn]
  apply Codec.tabulate
  intro o
  apply Codec.tabulate
  intro j
  rfl

theorem profile_spec (hd : 24 ∣ d) (hk : Function.Injective k) (hl : Function.Injective l)
    (a : Fin n → ℕ) {x : Fin n → ℝ} (hx : ∀ o, 0 ≤ x o) (hs : ∑ o, x o = 1)
    (ha : Represents d x (List.ofFn a)) (t : Branch.Row) :
    ∃ Q : Fin n → Bin → ℝ,
      (∀ o j, (numerators d a k l t o j : ℝ) = d * Q o j) ∧
      Coupling x width Q ∧ Priority k ahead x width (value t) Q ∧
      Priority l behind x width (value t) Q ∧
      (∑ j, entries (fun o => Q o j)) ≤ entries x + 72 := by
  have ht : ∀ p : Bin → ℕ, Function.Injective p → ∀ A : Finset (Fin n),
      (∑ j, front p width (∑ o ∈ A, x o) j) = ∑ o ∈ A, x o := by
    intro p hp A
    exact total_front hp width_nonneg (sum_nonneg fun o _ => hx o)
      ((sum_le_sum_of_subset_of_nonneg (subset_univ A) (f := x) (fun o _ _ => hx o)).trans
        (hs.trans width_total.symm).le)
  have h := assign hd hk hl (value t) (fun A => ∑ o ∈ A, x o)
    (schedule t) (nodup t) (sorted t) x hx
  rw [cover] at h
  obtain ⟨Q,hshow,hQ,hr,hc,h₁,h₂,hsize⟩ :=
    h (width_total.trans hs.symm) (fun A _ => (ht ahead first_inj A).le)
      (fun A _ => (ht behind last_inj A).le) ha
  exact ⟨Q,fun o j => (hshow j (mem_univ _)).get o,⟨hQ,hr,fun j => hc j (mem_univ _)⟩,
    dom_to_priority (ht ahead first_inj) h₁,dom_to_priority (ht behind last_inj) h₂,
    by simpa only [card_univ,Bin,Fintype.card_fin,show 3 * 24 = 72 from rfl] using hsize⟩

#print axioms run_eq
#print axioms profile_spec
end WTAP.Frontier.Placement
