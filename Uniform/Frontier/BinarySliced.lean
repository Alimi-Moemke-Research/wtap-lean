module

public import Uniform.Frontier.BinaryRounding

@[expose] public section


/-! # A family of potentials indexed by activation mass

Increasing the activation mass can move to a larger slice. It therefore
can only improve the comparison in the terminal deficit argument.
No continuity in the second coordinate is required. -/
noncomputable section
namespace WTAP.BinaryEnvelope.Sliced
open Finset Geometry
open scoped Classical
variable {g μ k : ℝ} {Y : ℝ → ℝ → ℝ}
    {n : ℕ} {E L : Type} [Fintype L] [Fintype E] {D : Price.Tree (Fin n) E}

def gain (Y : ℝ → ℝ → ℝ) (μ : ℝ) (c : Counts n) (P : ℕ → ℝ → ℝ)
    (i : ℕ) (a d : ℝ) : ℝ :=
  max (drop (fun z => Y z (c.q i)) μ (P i (c.q i)) (c.r i) a - max (Y (c.r i) (c.q i) - μ*c.q i - d) 0) 0

/-- The suffix estimate closes the execution, even when the last target
is negative or the requested shared drop vanishes. -/
theorem finish (H : Certificate g μ k Y)
    (c : Counts n) (hd : ∀ i < n, 0 ≤ c.d i) (P : ℕ → ℝ → ℝ) (u B : ℕ → ℝ) (hu : u 0 ≤ 1)
    (h : Progress c u μ k P (gain Y μ c P) B) : u n ≤ 0 := by
  let T (i : ℕ) := Y (c.r i) (c.q i) - μ*c.q i
  refine terminal_deficit n u T B (c.request μ P) (fun i => gain Y μ c P i (c.a i)) k
    ?_ ?_ h.mono ?_ ?_ h.repair ?_ h.schedule
  · simpa only [T,c.r0,c.q0,H.start,mul_zero,sub_zero] using hu
  · simp only [T,c.r1,c.q1,mul_one]
    linarith only [H.finish]
  · intro i _ d e hde
    exact max_le_max (sub_le_sub_left (max_le_max (sub_le_sub_left hde _) le_rfl) _) le_rfl
  · intro i _ d e hde
    unfold gain
    dsimp only
    have hh : max (Y (c.r i) (c.q i) - μ*c.q i - d) 0 ≤ max (Y (c.r i) (c.q i) - μ*c.q i - e) 0 + (e-d) :=
      max_le (by linarith only [le_max_left (Y (c.r i) (c.q i) - μ*c.q i - e) 0])
        (add_nonneg (le_max_right _ _) (sub_nonneg.mpr hde))
    generalize drop (fun z => Y z (c.q i)) μ (P i (c.q i)) (c.r i) (c.a i) = b
    have hb := le_max_left (b - max (Y (c.r i) (c.q i) - μ*c.q i - d) 0) 0
    have hz := le_max_right (b - max (Y (c.r i) (c.q i) - μ*c.q i - d) 0) 0
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    exact max_le (by linarith only [hh,hb]) (by linarith only [hz,hde])
  · intro i hi
    have hq : c.q i ≤ c.q (i+1) := by
      rw [c.activation i hi]
      exact le_add_of_nonneg_right (hd i hi)
    have hqr : c.q (i+1) ≤ c.r (i+1) := by
      rcases (Nat.succ_le_of_lt hi).eq_or_lt with he|hl
      · rw [show i+1 = n from he,c.r1,c.q1]
      · exact c.qr _ hl
    have hr : c.r (i+1) ≤ 1 := by rw [c.birth i hi]; exact c.cap i hi
    have hm := H.mono (c.r (i+1)) ⟨((c.qn i hi).trans hq).trans hqr,hr⟩
      ⟨c.qn i hi,hq.trans hqr⟩ ⟨(c.qn i hi).trans hq,hqr⟩ hq
    simp only [T,gain, sub_self, max_self, sub_zero, drop, Counts.request]
    have hpos := le_max_left
      (Y (c.r i) (c.q i) - Y (c.r i+c.a i) (c.q i) - min (μ*c.a i) (P i (c.q i))) 0
    rw [← c.birth i hi] at hpos
    rw [← c.birth i hi]
    linarith only [hm,hpos,congrArg (μ * ·) (c.activation i hi)]

private theorem nonnegative (A : Price.Arms D L) {x : L → ℝ}
    (hx : ∀ l, 0 ≤ x l) {c : E → Counts n} (hc : Price.Aligned A x c)
    (e : E) (i : ℕ) (hi : i < n) : 0 ≤ (c e).d i := by
  rw [hc.activation e ⟨i,hi⟩]
  exact sum_nonneg fun l _ =>
    mul_nonneg (hx l) (add_nonneg (A.M_nonneg _ _ _ _) (A.M_nonneg _ _ _ _))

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
    (fun e u B => Sliced.finish H (c e) (nonnegative U hn ha e) (P e) u B)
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
end WTAP.BinaryEnvelope.Sliced
end
