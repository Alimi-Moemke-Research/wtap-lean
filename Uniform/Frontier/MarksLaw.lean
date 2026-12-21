module

public import Uniform.Frontier.MarksBatch
public import Uniform.Frontier.RealOddCore
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
Interpret each emitted cell as one outcome, indexed by its parent atom
and a local address. No product of mark spaces is enumerated. Expectations
of arbitrary tests of the parent and any one piece use the original
two-dimensional placement table.
-/
namespace WTAP.Frontier.Marks
open Finset
noncomputable section

private theorem sum_get (xs : List Cell) (f : Cell → ℕ) :
    ∑ i, f (xs.get i) = (xs.map f).sum := by
  simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_apply] using
    congrArg (fun ys => (ys.map f).sum) (List.ofFn_get xs)

variable {n p m : ℕ} (x : Fin n → ℕ) (Q : Fin p → Fin n → Fin m → ℕ)

abbrev Index := Σ i : Fin n, Fin (run (atom x Q i)).length

theorem index_card :
    Fintype.card (Index x Q) = ((batch (encode x Q)).map List.length).sum := by
  simp [Index,Fintype.card_sigma,batch_spec,List.map_ofFn,List.sum_ofFn]

variable (hq : ∀ l i, ∑ j, Q l i j = x i)

def pick (i : Fin n) (t : Fin (run (atom x Q i)).length) (l : Fin p) : Fin m :=
  ⟨((run (atom x Q i)).get t).2.getD l.val 0,atom_valid x Q hq i (List.get_mem _ t) l⟩

include hq

theorem pick_total (i : Fin n) :
    ∑ t, ((run (atom x Q i)).get t).1 = x i :=
  (sum_get _ Prod.fst).trans (atom_total x Q hq i)

theorem pick_marginal (i : Fin n) (l : Fin p) (j : Fin m) :
    ∑ t, (if pick x Q hq i t l = j then ((run (atom x Q i)).get t).1 else 0) = Q l i j := by
  simp only [pick,Fin.ext_iff]
  exact (sum_get _ (fun c => if c.2.getD l.val 0 = j.val then c.1 else 0)).trans
    (atom_marginal x Q hq i l j)

variable {d : ℕ} (hd : 0 < d) (hx : ∑ i, x i = d)

def law (hd : 0 < d) (hx : ∑ i, x i = d) : Local.Law (Fin n × (Fin p → Fin m)) where
  ι := Index x Q
  mass t := (((run (atom x Q t.1)).get t.2).1 : ℝ) / d
  out t := (t.1,pick x Q hq t.1 t.2)
  nonneg _ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  total := by
    rw [Fintype.sum_sigma]
    simp only [← sum_div,← Nat.cast_sum,pick_total x Q hq,hx]
    exact div_self (Nat.cast_ne_zero.mpr hd.ne')

theorem law_positive (t : (law x Q hq hd hx).ι) : 0 < (law x Q hq hd hx).mass t :=
  div_pos (Nat.cast_pos.mpr (positive (List.get_mem _ t.2))) (Nat.cast_pos.mpr hd)

theorem law_grid (t : (law x Q hq hd hx).ι) :
    ∃ a : ℕ, (d:ℝ) * (law x Q hq hd hx).mass t = a := by
  refine ⟨((run (atom x Q t.1)).get t.2).1,?_⟩
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')

theorem avg_parent (φ : Fin n → ℝ) :
    (law x Q hq hd hx).avg (fun t => φ t.1) = ∑ i, (x i : ℝ) / d * φ i := by
  rw [Local.Law.avg]
  change ∑ t : Index x Q, (((run (atom x Q t.1)).get t.2).1 : ℝ) / d * φ t.1 = _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  simp only [← sum_mul,← sum_div,← Nat.cast_sum,pick_total x Q hq]

theorem avg_mark (l : Fin p) (φ : Fin n → Fin m → ℝ) :
    (law x Q hq hd hx).avg (fun t => φ t.1 (t.2 l)) =
      ∑ i, ∑ j, (Q l i j : ℝ) / d * φ i j := by
  rw [Local.Law.avg]
  change ∑ t : Index x Q, (((run (atom x Q t.1)).get t.2).1 : ℝ) / d *
    φ t.1 (pick x Q hq t.1 t.2 l) = _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  simp only [← pick_marginal x Q hq i l,Nat.cast_sum,sum_div,sum_mul]
  rw [sum_comm (f := fun j t => ((if pick x Q hq i t l = j then
    ((run (atom x Q i)).get t).1 else 0 : ℕ) : ℝ) / d * φ i j)]
  simp [ite_div,ite_mul]

#print axioms index_card
#print axioms law_positive
#print axioms law_grid
#print axioms avg_parent
#print axioms avg_mark
end
end WTAP.Frontier.Marks
