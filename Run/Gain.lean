module

public import Run.Miss
public import Run.RowsCore

@[expose] public section

/-!
The joint LP has one parent for each actual support point.  Its variables
are unconditional masses.  The analytic two-chain theorem yields a feasible
point, without computing its witnesses.  Conversely any solution on this
finite support gives the required edge gains after conditional rounding.
-/
noncomputable section
namespace WTAP.Frontier.Coupling
open WTAP.Time Trimming Finset BinaryEnvelope RowCalc
open scoped Classical

variable {I : Input} {D : Law (RealPiece I)} {t : Compress.Table}
    (v : Raw.Vertices I) (u : Codec.View (realOrder I) D t)

def mass (i : Fin D.support.card) := D.p (u.order i).val

def budget (l : Sharing.Count I v) := g * Trim.size (Sharing.piece I v l)

def gains (I : Input) (Y : ℝ → ℝ → ℝ) (P : Fin I.e → ℕ → ℝ → ℝ) : Trace.Gain I :=
  fun e => Sliced.gain Y μ (realCounts I e) (P e)

def target (D : Law (RealPiece I)) (Φ : Trace.Gain I) (e : Fin I.e) :=
  D.miss (Trace.path I) e - Trace.gain I Φ e v.val (D.miss (Trace.path I) e)

theorem missing_eq (i : Fin D.support.card) (e : Fin I.e) :
    e ∈ misses u i ↔ (u.order i).val ∈ Orders.missing D (Trace.path I) e := by
  simp [misses]

theorem mass_pos (i : Fin D.support.card) : 0 < mass u i :=
  Codec.mem_support.mp (u.order i).property

theorem missed_total (e : Fin I.e) :
    (∑ i, if e ∈ misses u i then mass u i else 0) = D.miss (Trace.path I) e := by
  simpa only [JointBuy.missed, sum_filter, missing_eq, mass] using
    JointBuy.missed_sum u.order (Trace.path I) e

private theorem scale_load {L E : Type} [Fintype L] [DecidableEq E] (p : L → Finset E)
    (w : ℝ) (a : L → ℝ) (e : E) :
    Local.load p (fun l => w * a l) e = w * Local.load p a e := by
  simp [Local.load,mul_sum,mul_ite]

set_option maxHeartbeats 1400000 in
theorem feasible {Y : ℝ → ℝ → ℝ} {P : Fin I.e → ℕ → ℝ → ℝ}
    {s : Fin I.e → ℕ → Side g}
    (R : Sliced.Rows (Events.pieceArms I) (realCounts I) μ k Y s P)
    (hu : Uses D (Trace.allow I v.val)) :
    ∃ y, JointLP.Good (Offer.path I v) (misses u) (mass u) (budget v)
      (target v D (gains I Y P)) y := by
  let A := Events.pieceArms I
  let δ := fun e => Trace.gain I (gains I Y P) e v.val (D.miss (Trace.path I) e)
  let x := fun i : Sharing.Label I v => Trim.size i.val
  let F := Joint.paths (Trace.path I) A.birth v
  obtain ⟨z,hz⟩ := Local.Binary.offers_of_tests v A (x := Trim.size)
    (fun p => (Trim.size_pos p).le) (by norm_num [g] : 0 ≤ g)
    (fun e => s e v.val) (R.hcomp v)
    (G := Trace.gain I (gains I Y P)) (by
      intro e d _
      have hf := BinaryEnvelope.fresh_bound (Raw.realArms I) (Raw.realCut I)
        (Raw.key_injective I) v e
      simpa only [WTAP.load,Local.load,Trace.gain,gains,Sliced.gain,A] using (R.test e v).raw hf (((realCounts I e).an v.val v.isLt).trans hf) d) D hu
  let f := Sharing.freshOrder I v
  let y := fun (i : Fin D.support.card) l => mass u i * (x (f l) * z (f l) (u.order i).val)
  refine ⟨y,fun i l => mul_nonneg (mass_pos u i).le
    (mul_nonneg (Trim.size_pos _).le (hz.nonneg _ _)),?_,?_⟩
  · intro l
    have H := mul_le_mul_of_nonneg_right (hz.budget (f l)) (Trim.size_pos (f l).val).le
    rw [sum_mul] at H
    refine le_trans ?_ H
    rw [← Codec.sum_support D u.order
      (fun a => D.p a * z (f l) a * Trim.size (f l).val) (by intro a ha; simp [ha])]
    exact sum_le_sum fun i _ => by simp only [y,x,mass]; exact le_of_eq (by ring)
  · intro e
    let a := fun o => Local.load F (fun j => x j * z j o) e
    have hg : δ e ≤ ∑ o ∈ Orders.missing D (Trace.path I) e, D.p o * min (a o) 1 :=
      hz.gain (fun j => (Trim.size_pos j.val).le) D.nonneg e
    rw [Orders.missing,absent,sum_filter] at hg
    rw [← Codec.sum_support D u.order
      (fun o => if 0 < D.p o ∧ ¬ covered (Trace.path I) o e then D.p o * min (a o) 1 else 0)
      (by intro o ho; simp [ho])] at hg
    change _ ≤ D.miss (Trace.path I) e - δ e
    rw [le_sub_iff_add_le,← missed_total u e]
    apply le_trans (add_le_add le_rfl hg)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hi : e ∈ misses u i ↔ 0 < D.p (u.order i).val ∧ ¬ covered (Trace.path I) (u.order i).val e := by
      simp [missing_eq,Orders.missing,absent]
    have hl : Local.load (Offer.path I v) (y i) e = mass u i * a (u.order i).val := by
      unfold y
      rw [scale_load]
      congr 1
      exact f.sum_comp (fun j => if e ∈ F j then x j * z j (u.order i).val else 0)
    by_cases h : e ∈ misses u i
    · rw [ite_eq_left h,ite_eq_left (hi.mp h),ite_eq_left h,hl]
      change _ + mass u i * min _ _ ≤ _
      rw [mul_min_of_nonneg _ _ (mass_pos u i).le,mul_one]
      rcases le_total (mass u i * a (u.order i).val) (mass u i) with hle | hle
      · rw [min_eq_left hle,max_eq_left (sub_nonneg.mpr hle),sub_add_cancel]
      · rw [min_eq_right hle,max_eq_right (sub_nonpos.mpr hle),zero_add]
    · simp [h,mt hi.mpr h]

end WTAP.Frontier.Coupling
end
