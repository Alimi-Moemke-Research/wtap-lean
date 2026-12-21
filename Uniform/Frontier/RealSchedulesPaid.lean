module

public import Uniform.Frontier.RealSchedules
public import Uniform.Frontier.RealGeometry
public import Uniform.Frontier.RealInputMode

@[expose] public section

/-!
A paid schedule exists on the trimmed pieces for every allowed mode.
The proof is the Mode.paid argument of Time.Schedule.
-/
namespace WTAP.Time.Schedule
open Price Geometry
variable {E L : Type} {n : ℕ}

variable [Fintype E] [Fintype L] {D : Tree (Fin n) E}
    {A : Arms D L} {k : L → ℕ} {x : L → ℝ}

theorem Mode.paid (h : Cut (Geometry.path A) x) (hk : Function.Injective k)
    (ho : Ordered A k) {m : Mode E} (hm : m.allowed D (Geometry.counts A h hk)) :
    ∃ w, Paid (arms A k x) Trim.size (Geometry.counts A h hk) m.μ m.k m.P w := by
  let c := Geometry.counts A h hk
  let U := arms A k x
  have hc : Aligned U Trim.size c := ⟨d_eq A h hk,a_le A h hk⟩
  have hp : ∀ p : Piece A k x, 0 ≤ Trim.size p := fun p => (Trim.size_pos p).le
  cases m with
  | elementary => exact schedule_elem U Trim.size hp (retained A h ho) c hc
  | strong t => exact schedule_strong U Trim.size hp (retained A h ho) c hc t hm

#print axioms Mode.paid
end WTAP.Time.Schedule
