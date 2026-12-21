module

public import Uniform.Frontier.History

@[expose] public section

/-!
Only the link marginals are needed at release. The final reduction
uses an empty list of incidence rows, so the support has at most one
more element than the number of original links. This bound applies to
the serialized law returned by the full controller.
-/
namespace WTAP.Frontier
open WTAP.Time

def Tight (I : Input) (β : ℝ) (y : Tape) : Prop :=
  ∃ (Q : Law (Fin I.l)) (d : ℕ),
    Packed (outLab I.l) Q d y ∧
    Q.support.card ≤ 1 + I.l ∧
    (∀ S, 0 < Q.p S → Undirected.Augments I.T I.ends S) ∧
    (∀ l, Q.marg l ≤ β * (I.r l : ℝ))

theorem Tight.good {I : Input} {β : ℝ} {y : Tape} (h : Tight I β y) : Good I β y := by
  obtain ⟨Q,d,p,size,aug,bound⟩ := h
  exact ⟨Q,d,p,size.trans (Nat.le_add_right _ _),aug,bound⟩

namespace Codec

theorem finalize_tight {X : Type} [Fintype X] {lab : Fin (Fintype.card X) ≃ X}
    {D : Law X} {d : ℕ} {a : Tape} (I : Input) (β : ℝ) (f : X → Fin I.l)
    (p : Packed lab D d a)
    (aug : ∀ s, 0 < (D.project f).p s → Undirected.Augments I.T I.ends s)
    (bound : ∀ j, (D.project f).marg j ≤ β * (I.r j : ℝ)) :
    Tight I β (finalize (I.raw,parents lab f,a)) := by
  obtain ⟨_,h⟩ := collapse_packed I f p
  have eq := run_eq h (rs := []) (by simp [Masks.Sized])
  obtain ⟨Q,b,hq,sub,size,marg⟩ := purchases_only h
  rw [Fintype.card_fin] at eq hq size
  simp only [finalize,finish,links_raw,eq]
  refine ⟨Q,b,hq,size,?_,?_⟩
  · intro s hs
    exact aug s (mem_support.mp (sub (mem_support.mpr hs)))
  · rw [marg]
    exact bound

end Codec

theorem tight {s : Trimming.Context → Tape} {β : ℝ} (h : History.Complete s β)
    (I : Input) : Tight I β (History.distribution s I.raw) := by
  obtain ⟨D,d,p,aug,bound⟩ := h.solved I
  simp only [History.distribution,rounded,Trimming.generate,Trimming.realParents]
  exact Codec.finalize_tight I β (Trace.parent I) p aug bound

#print axioms Tight.good
#print axioms tight
end WTAP.Frontier
