module

public import Uniform.Frontier.BinaryFork
public import Uniform.Frontier.BinaryOffers
public import Uniform.Frontier.BinaryProgress
public import Uniform.Frontier.BinaryWeighted
public import Uniform.Frontier.TraceProject

@[expose] public section


/-!
From a scalar certificate to simultaneous marginal bounds on every
undirected tree. All choices of arms, priority, rows and schedules are
internal. The only parameter left to verify is independent of the tree.
-/
noncomputable section
namespace WTAP.BinaryEnvelope
open Finset Geometry
open scoped Classical
variable {g μ k : ℝ} {Y : ℝ → ℝ}
    {n : ℕ} {E L : Type} [Fintype L] [Fintype E] {D : Price.Tree (Fin n) E}

theorem Certificate.on_parts (H : Certificate g μ k Y)
    (A : Price.Arms D L) (hd : ∀ v, (univ.filter fun e => D.src e = v).card ≤ 2)
    {x : L → ℝ} (h : Cut (path A) x) {f : L → ℕ} (hi : Function.Injective f)
    (ho : Ordered A f) :
    Rounding (path (arms A f x)) Trim.size (g + 2*μ) := by
  let U := arms A f x
  let c := counts A h hi
  have ha : Price.Aligned U Trim.size c := ⟨d_eq A h hi, a_le A h hi⟩
  have hn : ∀ p : Piece A f x, 0 ≤ Trim.size p := fun p => (Trim.size_pos p).le
  have hr := retained A h ho
  obtain ⟨s,P,R⟩ := H.choose U Trim.size hn hr c ha hd
  obtain ⟨w, hw⟩ := Price.schedule_counts U Trim.size hn hr c ha μ k H.hμ H.hk P
    R.hf R.hbranch R.hbud
  refine Exec.execute (plan A f x) hw (fun e => gain Y μ (c e) (P e)) ?_
    (fun e u B => BinaryEnvelope.finish H.start H.finish (c e) (P e) u B)
  intro i hlt
  let v : Fin n := ⟨i,hlt⟩
  refine Local.Binary.of_tests v U hn H.hg (fun e => s e i) (R.hcomp v)
    (G := fun e t => gain Y μ (c e) (P e) t ((c e).a t)) ?_ (hd v)
  intro e d _
  have hf := fresh_bound A h hi v e
  exact (R.test e v).raw hf (((c e).an i hlt).trans hf) d

theorem Certificate.binary (H : Certificate g μ k Y) :
    BinaryExpansion.BinaryRounding (g + 2*μ) := by
  intro m F C _ _ T r hr hd tips x hx
  rw [← Rooted.path_eq T hr tips] at hx ⊢
  let A := Rooted.arms T hr tips
  let f := rankBy (fun l => (A.birth l).val)
  have ho : Ordered A f := by
    intro i l hi
    by_contra! h
    exact hi.not_ge (rankBy_lt (fun l => (A.birth l).val) (Fin.lt_def.mp h)).le
  obtain ⟨U,hu,hm⟩ := H.on_parts A hd hx (rankBy_inj _) ho
  obtain ⟨hc,hb,_⟩ := project_last A hx U hu hm
  exact ⟨_,hc,hb⟩

open Undirected
variable {V : Type} [Fintype V] {T : E → Bool → V}

theorem Certificate.distribution (H : Certificate g μ k Y)
    (hT : IsTree T) (ends : L → Bool → V) {x : L → ℝ}
    (hx : Cut (Undirected.path T ends) x) :
    ∃ Q : Law L, (∀ s, 0 < Q.p s → Augments T ends s) ∧
      (∀ l, Q.marg l ≤ (g + 2*μ) * x l) :=
  BinaryExpansion.distribution H.binary hT ends hx

theorem Certificate.gap (H : Certificate g μ k Y)
    (hT : IsTree T) (ends : L → Bool → V) {x : L → ℝ}
    (hx : Cut (Undirected.path T ends) x) (c : L → ℝ) (hc : ∀ l, 0 ≤ c l) :
    ∃ S, Augments T ends S ∧ ∑ l ∈ S, c l ≤ (g + 2*μ) * ∑ l, c l * x l :=
  BinaryExpansion.gap H.binary hT ends hx c hc

#print axioms Certificate.binary
#print axioms Certificate.distribution
#print axioms Certificate.gap
end WTAP.BinaryEnvelope
end
