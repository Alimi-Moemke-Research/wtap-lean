module

public import Uniform.Frontier.RealOrders
public import Uniform.Frontier.View

@[expose] public section

/-!
For each cell of a marked law, buy from its conditional local distribution.
Each pair of indices represents the union of the parent set with the
selected fresh labels. Different pairs may describe the same union.
-/
noncomputable section
namespace WTAP.Frontier.JointBuy
open Finset Orders
open scoped Classical

variable {E C L R Ω : Type}

def pairs (order : Ω → Finset L) (D : Local.Law (Ω × R))
    (K : D.ι → Local.Law (Finset C)) : Local.Law (Finset L × Finset C) where
  ι := Σ i, (K i).ι
  mass t := D.mass t.1 * (K t.1).mass t.2
  out t := (order (D.out t.1).1, (K t.1).out t.2)
  nonneg t := mul_nonneg (D.nonneg t.1) ((K t.1).nonneg t.2)
  total := by
    rw [Fintype.sum_sigma]
    simp only [← mul_sum, Local.Law.total, mul_one]

theorem pairs_avg (order : Ω → Finset L) (D : Local.Law (Ω × R))
    (K : D.ι → Local.Law (Finset C)) (φ : Finset L × Finset C → ℝ) :
    (pairs order D K).avg φ = ∑ i, D.mass i * (K i).avg
      (fun S => φ (order (D.out i).1,S)) := by
  rw [Local.Law.avg]
  change ∑ t : Σ i, (K i).ι, D.mass t.1 * (K t.1).mass t.2 *
    φ (order (D.out t.1).1, (K t.1).out t.2) = _
  rw [Fintype.sum_sigma]
  simp only [Local.Law.avg,mul_sum,mul_assoc]

variable [Fintype L]

def buy (order : Ω → Finset L) (D : Local.Law (Ω × R))
    (K : D.ι → Local.Law (Finset C)) (label : C → L) : Law L :=
  update (pairs order D K) label

def missed [Fintype Ω] (order : Ω → Finset L) (old : Law L) (path : L → Finset E) (e : E) :=
  univ.filter (fun i => order i ∈ missing old path e)

variable {old : Law L}

theorem order_sum (order : Fin old.support.card ≃ ↥old.support)
    (φ : Finset L → ℝ) :
    ∑ i, old.p (order i).val * φ (order i).val = ∑ o, old.p o * φ o :=
  Codec.sum_support old order (fun o => old.p o * φ o) (by intro o ho; simp [ho])

theorem missed_sum (order : Fin old.support.card ≃ ↥old.support)
    (path : L → Finset E) (e : E) :
    (∑ i ∈ missed (fun i => (order i).val) old path e, old.p (order i).val) =
      old.miss path e := by
  rw [missed,sum_filter,← missing_total]
  refine (Codec.sum_support old order (fun s => if s ∈ missing old path e then old.p s else 0)
    (by intro s hs; simp [hs])).trans ?_
  rw [← sum_filter]
  simp

#print axioms missed_sum
end WTAP.Frontier.JointBuy
