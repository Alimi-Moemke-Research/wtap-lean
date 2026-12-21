module

public import Run.Batch
public import Run.Joint
public import Run.JointPack
public import Run.Target
public import Run.Union

@[expose] public section

/-! A complete binary sharing visit.  All quantifiers over real laws,
potentials and profiles occur in the specification of the tape program.
Only the computed rows and the current rational table are needed at run time. -/
namespace WTAP.Frontier.Coupling
open WTAP.Time Trimming RowCalc Turing.MultiTapeTM BinaryEnvelope

def share (s : Purchase.Solver) (r : Context → Data) (z : Sharing.Job) : Compress.Table :=
  let cs := caps z (r z.1) (missNums z)
  ExactBatch.run s (z,JointLP.solve (issue z cs (flags z)))

variable {s : Purchase.Solver} {r : Context → Data}

theorem share_time (hs : ComputableInPolyTime s Offer.dataEnc Purchase.outputEnc)
    (hr : ComputableInPolyTime r contextEnc dataEnc) :
    ComputableInPolyTime (share s r) Sharing.jobEnc Compress.tableEnc := by
  have z := ComputableInPolyTime.id' (encIn := Sharing.jobEnc)
  have cs := caps_time.comp (z.prod ((hr.comp z.fst').prod missNums_time))
  have p := issue_time.comp (z.prod (cs.prod flags_time))
  exact (ExactBatch.run_time hs).comp (z.prod (JointLP.solve_time.comp p))

set_option maxHeartbeats 1400000 in
theorem shares (hs : ExactLocal.Solves s) {I : Input}
    {Y : ℝ → ℝ → ℝ} {P : Fin I.e → ℕ → ℝ → ℝ} {sides : Fin I.e → ℕ → Side g}
    (hdeg : Degree I) (R : Sliced.Rows (Events.pieceArms I) (realCounts I) μ k Y sides P)
    (hc : Correct I Y P (r (context I.raw))) {a : Allocation.Prepared}
    (ha : Pay.Cleared I P a) :
    Trace.Shares (share s r) ExactBatch.n ExactBatch.b I a g (Pay.gains I Y P) := by
  intro i D t hi u hused hsize
  let v : Raw.Vertices I := ⟨i,hi⟩
  let d := Trace.denominator a t
  let z : Sharing.Job := (context I.raw,v.val,d,t)
  have hd : 0 < d := Nat.mul_pos ha.positive (Codec.common_pos _)
  have hdiv : Codec.common t.2 ∣ d := dvd_mul_left _ _
  have hgrid : 100000000 * (table I).D ∣ d := ha.scale.trans (dvd_mul_right _ _)
  have ex := feasible v u R hused
  have hpos (e : Fin I.e) : 0 ≤ target v D (gains I Y P) e := by
    obtain ⟨y,h⟩ := ex
    exact (Finset.sum_nonneg fun j _ => ite_nonneg (le_max_right _ _) le_rfl).trans (h.2.2 e)
  obtain ⟨c,he,hc'⟩ := caps_spec I v t d hgrid hd hc (missNums z) D
    (missNums_spec I v u d hdiv) hpos
  obtain ⟨b,hiss,hb⟩ := issue_spec I v u d hd hdiv hgrid c (misses u)
  obtain ⟨q,hq,hgood,hg⟩ := JointLP.solve_spec (Sharing.weight I u d) b c
    (Offer.path I v) (misses u) hd (w := mass u) (β := budget v)
    (γ := target v D (gains I Y P)) (Sharing.weight_eq I u d hdiv) hb hc' ex
  have hresult : share s r z =
      ExactBatch.run s (z,List.ofFn fun i => List.ofFn (q i)) := by
    simp only [share,z,he,flags_spec I v u d,hiss,hq]
  obtain ⟨bound,K,hk,hit,hview⟩ :=
    ExactBatch.run_spec hs v u a d q (hdeg v) hsize hd hdiv hgood.1 hg
  dsimp only
  rw [show Trace.job (context I.raw) a i t = z from rfl,hresult]
  exact ⟨bound,_,hview,shared v u hused hgood K hk hit⟩

#print axioms share_time
#print axioms shares
end WTAP.Frontier.Coupling
