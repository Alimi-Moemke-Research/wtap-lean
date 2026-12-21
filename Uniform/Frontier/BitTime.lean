module

public import Uniform.Frontier.Main

@[expose] public section

/-!
Separate the computation and all bit bounds from the fixed numerical
test. Choose the machine, time bounds, space bounds and output length
polynomial before using that test. The distribution also precedes every
cost vector in the quantifier order.
-/
namespace WTAP.Frontier.Main
open WTAP.Time WTAP.Time.Selection.Rational Trimming Turing.MultiTapeTM

/-- The integer kernel and compression bounds supply fixed constants,
independent of all inputs and of the certificate. -/
theorem implementation :
    ∃ f : Context → Tape,
      ComputableInPolyTime (History.distribution f) encBits encBits ∧
      (Cert.IntCheck.accepted = true → History.Complete f (93333/50000)) := by
  obtain ⟨K⟩ := Active.kernelBound_exists
  obtain ⟨c,e,hce⟩ := Trace.factors
  let s := Active.solve K Separator.run
  have ht := Trace.advance_time (Purchase.run_time (Active.solve_time K Separator.run_time))
  have hb := Trace.bill_time c e Purchase.n_time Purchase.b_time
  let f := History.controller (Purchase.run s) Purchase.n Purchase.b c e Selection.select
  have hf : ComputableInPolyTime f contextEnc encBits :=
    History.solve_time ht hb Selection.select_time
  refine ⟨f,Codec.finalize_time.comp (ComputableInPolyTime.id'.prod (generate_time f hf)),?_⟩
  intro h
  exact History.strong h ht hb (fun I z hz =>
    Trace.cleared_visit hce hz (Purchase.shares (Active.solves K) I z hz))

private theorem packed_width {I : Input} {D : Law (Fin I.l)} {d : ℕ} {a : Tape}
    (h : Packed (outLab I.l) D d a) : digits d ≤ a.length := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  simp only [field,unary,List.length_append,List.length_replicate]
  omega

/-- The selected mask is cheapest among the positive atoms of this
very law, even in case of ties. The denominator of the law has at
most as many bits as the distribution output. -/
def Result (round : Tape → Tape) (I : Input) : Prop :=
  ∃ (Q : Law (Fin I.l)) (d : ℕ),
    Packed (outLab I.l) Q d (round I.raw) ∧
    digits d ≤ (round I.raw).length ∧
    Q.support.card ≤ 1 + I.l ∧
    (∀ S, 0 < Q.p S → Undirected.Augments I.T I.ends S) ∧
    (∀ l, Q.marg l ≤ 93333/50000 * (I.r l : ℝ)) ∧
    ∀ c : Fin I.l → ℚ, (∀ i, 0 ≤ c i) →
      let y := Cost.weighted round (I.raw ++ encode c)
      WTAP.Time.Selection.Rational.solution I c y ∧
      ∃ S, 0 < Q.p S ∧ y = mask (outLab I.l) S ∧
        ∀ T, 0 < Q.p T → (∑ i ∈ S, c i) ≤ ∑ i ∈ T, c i

theorem bit_time :
    ∃ (round : Tape → Tape) (k e : ℕ),
      TidyPolyTime round ∧ TidyPolyTime (Cost.weighted round) ∧
      (∀ a, (round a).length ≤ k * (a.length + 1)^e) ∧
      (Cert.IntCheck.accepted = true → ∀ I : Input, Result round I) := by
  obtain ⟨f,ht,correct⟩ := implementation
  obtain ⟨k,e,hsize⟩ := ht.polyBounded_length.exists_le
  refine ⟨History.distribution f,k,e,tidy ht,tidy (Cost.weighted_time ht),hsize,?_⟩
  intro h I
  obtain ⟨D,d,p,s,ha,hm⟩ := tight (correct h) I
  refine ⟨D,d,p,packed_width p,s,ha,hm,?_⟩
  intro c hc
  refine ⟨(correct h).solution I c hc,?_⟩
  rw [Cost.weighted_eq]
  exact Cost.select_optimal p c hc

#print axioms implementation
#print axioms bit_time
end WTAP.Frontier.Main
