module

public import Uniform.Frontier.RealBatch
public import Uniform.Frontier.RealSchedules

@[expose] public section


/-! Running a four-option schedule. Each option is charged once, even
if its segment is empty or the corresponding label is already present. -/
noncomputable section
namespace WTAP.Exec
open Finset Price
open scoped Classical
variable {n : ℕ} {E L : Type} [Fintype L] [Fintype E] {D : Tree (Fin n) E}
    {A : Arms D L} {path : L → Finset E}

namespace Options
variable (O : Options A path) (w : L → Choice → ℝ)

def events (i : ℕ) : Finset (L × Choice) :=
  univ.filter (fun p => (O.atTime p.1 p.2).val = i)

def cost (i : ℕ) (l : L) :=
  ∑ c, if (O.atTime l c).val = i then w l c else 0

theorem cost_sum (l : L) : ∑ i ∈ range n, O.cost w i l = ∑ c, w l c := by
  unfold cost
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_ite_eq, ite_eq_left (mem_range.mpr (O.atTime l c).isLt)]

theorem charge_eq (i : ℕ) (l : L) :
    charge Prod.fst (fun a : L × Choice => w a.1 a.2) (O.events i) l = O.cost w i l := by
  unfold charge events cost
  rw [sum_filter,Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_eq_single l]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · simp

theorem delivery_eq (v : Fin n) (e : E) :
    delivered (fun p : L × Choice => O.seg p.1 p.2)
      (fun p => w p.1 p.2) (O.events v.val) e = pad (Price.load A.M w e) v.val := by
  rw [delivered,events,sum_filter,Fintype.sum_prod_type,pad_val,Price.load]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro c _
  by_cases ht : O.atTime l c = v
  · simp [O.eqn,ht,mul_ite]
  · have hh : (O.atTime l c).val ≠ v.val := fun h => ht (Fin.ext h)
    simp [O.eqn,ht,hh]


theorem step (hw : ∀ l c, 0 ≤ w l c) (i : ℕ) (hi : i < n) :
    RepairStep path (allowed A.birth) (O.cost w) (fun e => pad (Price.load A.M w e)) i := by
  intro old hd
  let v : Fin n := ⟨i,hi⟩
  have ht (p : L × Choice) (hp : p ∈ O.events i) : (O.atTime p.1 p.2).val = i :=
    (mem_filter.mp hp).2
  obtain ⟨D', ha,hm,ho,hq⟩ := batch (path := path) hd Prod.fst
    (fun p : L × Choice => w p.1 p.2) (fun p => O.seg p.1 p.2) (O.events i)
    (fun p hp => by rw [← ht p hp]; exact O.chain p.1 p.2)
    (fun p hp => mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_iff.mpr
      ((Fin.le_def.mp (O.timing p.1 p.2)).trans_eq (ht p hp))⟩)
    (fun p _ => O.sub p.1 p.2) (fun p _ => hw p.1 p.2)
  exact ⟨D',ha,fun l => by rw [← O.charge_eq w i l]; exact hm l,ho,
    fun e => by change D'.miss path e ≤ max (old.miss path e - pad (Price.load A.M w e) v.val) 0; rw [← O.delivery_eq w v e]; exact hq e⟩

end Options

/-- All the local conditions may be established before any distribution
is constructed. The same schedule can be executed in every realization. -/
theorem execute {x : L → ℝ} {μ k g : ℝ} {c : E → Counts n} {P : E → ℕ → ℝ → ℝ}
    {w : L → Choice → ℝ} (O : Options A path) (hw : Paid A x c μ k P w)
    (Φ : E → ℕ → ℝ → ℝ → ℝ)
    (hj : ∀ i < n, SharedStep path (allowed A.birth) (sharedCost A.birth x g)
      (fun e t => Φ e t ((c e).a t)) i)
    (finish : ∀ e (u B : ℕ → ℝ), u 0 ≤ 1 →
      Progress (c e) u μ k (P e) (Φ e) B → u n ≤ 0) : Rounding path x (g+2*μ) := by
  refine round_of_steps c P Φ hj (O.step w hw.nonneg) ?_ ?_ hw.tail
    (fun e u => finish e u _)
  · intro l
    simp only [sharedCost, sum_ite_eq, mem_range, (A.birth l).isLt, ite_true,le_refl]
  · intro l
    rw [O.cost_sum, hw.total]

theorem elementary {x : L → ℝ} {c : E → Counts n} (O : Options A path)
    (hx : ∀ l, 0 ≤ x l) (hr : Retained A) (hc : Aligned A x c)
    (hj : ∀ i < n, SharedStep path (allowed A.birth) (sharedCost A.birth x 0.606)
      (fun e t z => (c e).a t * Elementary.W z) i) : Rounding path x 1.898 := by
  obtain ⟨w,hw⟩ := schedule_elem A x hx hr c hc
  rw [← Elementary.factor]
  exact execute O hw (fun _ _ a z => a * Elementary.W z) hj
    (fun e u B => elementary_deficit (c e) u B)

#print axioms execute
#print axioms elementary
end WTAP.Exec
end
