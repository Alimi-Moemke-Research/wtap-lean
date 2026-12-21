module

public import Uniform.Frontier.RealRepair
public import Uniform.Frontier.RealDeficit

@[expose] public section


/-! Composition of the repairs at a vertex and of all the vertices
in parent-before-child order. The active labels can grow with the stage.
All bounds refer to the original labels even when an action is for
a strict subinterval of its label. -/
noncomputable section
namespace WTAP
open Finset
open scoped Classical
variable {E L I : Type} [Fintype L]

theorem monotone_trunc {a b c : ℝ} (hb : 0 ≤ b) (h : c ≤ max a 0) :
    max (c-b) 0 ≤ max (a-b) 0 := by
  apply max_le _ (le_max_right _ _)
  rcases le_max_iff.mp h with h|h
  · exact (sub_le_sub_right h b).trans (le_max_left _ _)
  · exact (sub_nonpos.mpr (h.trans hb)).trans (le_max_right _ _)

def charge (label : I → L) (x : I → ℝ) (s : Finset I) (l : L) : ℝ :=
  ∑ i ∈ s, if l = label i then x i else 0

def delivered (seg : I → Finset E) (x : I → ℝ) (s : Finset I) (e : E) : ℝ :=
  ∑ i ∈ s, if e ∈ seg i then x i else 0

theorem batch {path : L → Finset E} {allowed : Finset L}
    {D : Law L} (hd : Uses D allowed) (label : I → L) (x : I → ℝ)
    (seg : I → Finset E) (s : Finset I)
    (hn : ∀ i ∈ s, Nested path allowed (seg i))
    (hl : ∀ i ∈ s, label i ∈ allowed)
    (hs : ∀ i ∈ s, seg i ⊆ path (label i)) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∃ D' : Law L, Uses D' allowed ∧
      (∀ j, D'.marg j ≤ D.marg j + charge label x s j) ∧
      (∀ e, D'.miss path e ≤ D.miss path e) ∧
      ∀ e, D'.miss path e ≤ max (D.miss path e - delivered seg x s e) 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨D,hd,fun j => ?_,fun _ => le_rfl,fun e => ?_⟩
    · simp [charge]
    · simp [delivered]
  | @insert i s hi ih =>
    have sub : s ⊆ insert i s := subset_insert i s
    obtain ⟨D₁,h₁,hm,ho,hq⟩ := ih (fun j hj => hn j (sub hj))
      (fun j hj => hl j (sub hj)) (fun j hj => hs j (sub hj)) (fun j hj => hx j (sub hj))
    have hmem : i ∈ insert i s := mem_insert_self _ _
    obtain ⟨D₂,h₂,hm',ho',hq'⟩ := one_repair h₁ (hn i hmem) (label i) (hl i hmem)
      (hs i hmem) (x i) (hx i hmem)
    refine ⟨D₂,h₂,?_,fun e => (ho' e).trans (ho e),?_⟩
    · intro j
      rw [charge,sum_insert hi]
      have h := hm j
      unfold charge at h
      linarith only [hm' j,h]
    · intro e
      rw [delivered,sum_insert hi]
      by_cases he : e ∈ seg i
      · rw [ite_eq_left he,hq' e he,add_comm (x i), ← sub_sub]
        exact monotone_trunc (hx i hmem) (hq e)
      · rw [ite_eq_right he,zero_add]
        exact (ho' e).trans (hq e)


/-- Local interface before ordering the vertices. -/
def SharedStep (path : L → Finset E) (allow : ℕ → Finset L)
    (J : ℕ → L → ℝ) (G : E → ℕ → ℝ → ℝ) (i : ℕ) : Prop :=
  ∀ old : Law L, Uses old (allow i) → ∃ w : Law L, Uses w (allow (i+1)) ∧
    (∀ l, w.marg l - old.marg l ≤ J i l) ∧
    (∀ e, w.miss path e ≤ old.miss path e) ∧
    ∀ e, w.miss path e ≤ old.miss path e - G e i (old.miss path e)

def RepairStep (path : L → Finset E) (allow : ℕ → Finset L)
    (C : ℕ → L → ℝ) (B : E → ℕ → ℝ) (i : ℕ) : Prop :=
  ∀ old : Law L, Uses old (allow (i+1)) → ∃ w : Law L, Uses w (allow (i+1)) ∧
    (∀ l, w.marg l ≤ old.marg l + C i l) ∧
    (∀ e, w.miss path e ≤ old.miss path e) ∧
    ∀ e, w.miss path e ≤ max (old.miss path e - B e i) 0

def Update (path : L → Finset E) (J C : ℕ → L → ℝ)
    (G : E → ℕ → ℝ → ℝ) (B : E → ℕ → ℝ) (i : ℕ) (u v : Law L) : Prop :=
  (∀ l, v.marg l - u.marg l ≤ J i l + C i l) ∧
  (∀ e, v.miss path e ≤ u.miss path e) ∧
  ∀ e, v.miss path e ≤ max (u.miss path e - G e i (u.miss path e) - B e i) 0

theorem perform {path : L → Finset E} {allow : ℕ → Finset L}
    {J C : ℕ → L → ℝ} {G : E → ℕ → ℝ → ℝ} {B : E → ℕ → ℝ}
    (n : ℕ) (hj : ∀ i < n, SharedStep path allow J G i)
    (hc : ∀ i < n, RepairStep path allow C B i) :
    ∃ D : ℕ → Law L, D 0 = Law.empty L ∧ Uses (D n) (allow n) ∧
      ∀ i < n, Update path J C G B i (D i) (D (i+1)) := by
  induction n with
  | zero =>
    refine ⟨fun _ => Law.empty L,rfl,?_,by simp⟩
    intro t ht
    by_cases h : t = ∅
    · simp [h]
    · simp [Law.empty,h] at ht
  | succ n ih =>
    obtain ⟨D,h₀,hn,hsteps⟩ :=
      ih (fun i hi => hj i (by omega)) (fun i hi => hc i (by omega))
    obtain ⟨mid,hm,hm₁,hm₂,hm₃⟩ := hj n (by omega) (D n) hn
    obtain ⟨new,ht,ht₁,ht₂,ht₃⟩ := hc n (by omega) mid hm
    let D' := fun t => if t ≤ n then D t else new
    refine ⟨D',by simpa [D'] using h₀, by simpa [D'] using ht,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with he|hlt
    · subst i
      simp only [D',le_refl,ite_true,Nat.not_succ_le_self,ite_false]
      refine ⟨fun l => ?_,fun e => (ht₂ e).trans (hm₂ e),fun e => ?_⟩
      · linarith only [hm₁ l,ht₁ l]
      · exact (ht₃ e).trans (max_le_max (sub_le_sub_right (hm₃ e) _) le_rfl)
    · simpa only [D',ite_eq_left hlt.le,ite_eq_left (show i + 1 ≤ n from hlt)] using hsteps i hlt


/-- Jump from one local transition per time to a distribution on covers. -/
theorem round_of_steps {path : L → Finset E} {allow : ℕ → Finset L}
    {J C : ℕ → L → ℝ} {B : E → ℕ → ℝ} {x : L → ℝ}
    {n : ℕ} (c : E → Counts n) {g μ k : ℝ} (P : E → ℕ → ℝ → ℝ)
    (Φ : E → ℕ → ℝ → ℝ → ℝ)
    (hj : ∀ i < n, SharedStep path allow J (fun e t => Φ e t ((c e).a t)) i)
    (hc : ∀ i < n, RepairStep path allow C B i)
    (hs : ∀ l, ∑ i ∈ range n, J i l ≤ g*x l)
    (hp : ∀ l, ∑ i ∈ range n, C i l ≤ 2*μ*x l)
    (ht : ∀ e j, j ≤ n → tailSum n j (fun t => (c e).request μ (P e) t - B e t) ≤ k)
    (finish : ∀ e (D : ℕ → ℝ), D 0 ≤ 1 → Progress (c e) D μ k (P e) (Φ e) (B e) →
      D n ≤ 0) : Rounding path x (g+2*μ) := by
  obtain ⟨D,h₀,_,hupdate⟩ := perform n hj hc
  have sp : Spend n D x g μ := ⟨J,C,h₀,fun i hi => (hupdate i hi).1,hs,hp⟩
  apply sp.finish
  intro e
  exact finish e (fun i => (D i).miss path e) ((D 0).miss_le_one path e)
    ⟨fun i hi => (hupdate i hi).2.1 e,fun i hi => (hupdate i hi).2.2 e,ht e⟩

#print axioms batch
#print axioms round_of_steps
end WTAP
end
