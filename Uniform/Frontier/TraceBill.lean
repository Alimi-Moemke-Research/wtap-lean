module

public import Uniform.Frontier.TraceVisit

@[expose] public section

/-!
The bit increment for a visit depends on the fixed allocation, the
pre-repair support bound and the factor introduced by local sharing.
All terms of this increment are computed before processing any visits.
-/
namespace WTAP.Frontier.Trace
open WTAP.Time Trimming Turing.MultiTapeTM ComputableInPolyTime

private theorem budget_time : ComputableInPolyTime
    (fun z : ℕ × ℕ => Compress.budget z.1 z.2)
    (encProd encUnary encUnary) encUnary := by
  polytime [Compress.budget]

theorem bill_time {n b : History.Bill} (c e : ℕ) (hn : History.Affordable n)
    (hb : History.Affordable b) : History.Affordable (bill c e n b) := by
  have x := fst contextEnc Allocation.preparedEnc
  have z := snd contextEnc Allocation.preparedEnc
  have d := unary_add' (count_time.comp x) (edges_time x.fst')
  have s := unary_add' hn ((length_list encRat).comp z.snd')
  have a := budget_time.comp (d.prod s)
  have f := (unary_pow e).comp (unary_succ.comp a)
  exact unary_add' (unary_add' (Codec.digits_time.comp z.fst') hb)
    (unary_mul' s (unary_mul' (const c) f))

theorem digits_mul_pow {a k b : ℕ} (ha : 0 < a) (hk : 0 < k) (hle : k ≤ 2 ^ b) :
    digits (a*k) ≤ digits a + b := by
  apply (Nat.log2_lt (Nat.mul_pos ha hk).ne').mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le Nat.lt_log2_self hle (hk.trans_le hle)

variable {I : Input} {z : Allocation.Prepared} {m : Schedule.Mode (Fin I.e)}
    {g : ℝ} {Φ : Gain I} {w : Weights I}
    {f : Sharing.Job → Compress.Table} {n b : History.Bill}

theorem advance_spec {c e : ℕ} (factor : FactorBound c e) (hz : Allocation.Cleared I m z)
    (hw : Allocation.Paid I m w)
    (he : ∀ i, Events.visit (context I.raw) z.2 i = (Events.order I i).map (Events.event I w))
    (hf : Shares f n b I z g Φ) :
    History.Advances (advance f) (bill c e n b) I z g Φ w := by
  intro i D t hi v hd size
  let x := context I.raw
  let s := f (job x z i t)
  let r := repair x z.2 i s
  obtain ⟨⟨hs,k,hk,hb,grid⟩,V,⟨vv⟩,shared⟩ := hf hi v hd size
  obtain ⟨hlen,R,⟨vr⟩,repaired⟩ := repair_spec hw (he i) hi vv shared.1
  obtain ⟨Q,hq,preserved,hcard⟩ := compress_spec I vr
  refine ⟨?_,Q,hq,Step.of_visit shared repaired preserved,hcard⟩
  have hdpos := denominator_pos hz t
  have hdiv : z.1 ∣ denominator z t * k := (allocation_dvd t).trans (dvd_mul_right _ _)
  have hgrid : OnGrid (denominator z t * k) r.2 :=
    repair_grid x i grid (allocation_grid hz hdiv)
  have hsupport : r.1.length ≤ n x z + z.2.length :=
    hlen.trans (Nat.add_le_add_right hs _)
  have hc := compress_width factor vr (Nat.mul_pos hdpos hk) hgrid hsupport
  have hd := (digits_mul_pow hdpos hk hb).trans (Nat.add_le_add_right (denominator_width hz t) _)
  have hr : edges (context I.raw).1 = I.e := edges_eq I
  rw [bill,Events.count_spec,hr]
  exact hc.trans (by simp only [← Nat.add_assoc]; exact Nat.add_le_add_right hd _)

theorem cleared_visit {c e : ℕ} (factor : FactorBound c e) (hz : Allocation.Cleared I m z)
    (hf : Shares f n b I z g Φ) :
    ∃ w, Allocation.Paid I m w ∧ History.Advances (advance f) (bill c e n b) I z g Φ w := by
  obtain ⟨q,hq,hw,_⟩ := hz.allocation
  refine ⟨_,hw,advance_spec factor hz hw ?_ hf⟩
  intro i
  rw [hq]
  exact Events.visit_spec I q i

#print axioms bill_time
#print axioms advance_spec
#print axioms cleared_visit
end WTAP.Frontier.Trace
