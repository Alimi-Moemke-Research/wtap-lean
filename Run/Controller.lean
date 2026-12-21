module

public import Run.Local
public import Run.Visit
public import Run.Expand
public import Run.BinaryCost
public import Run.OptimizeCore

@[expose] public section

/-! Composition on an arbitrary tree, starting with a feasible rational
vector. The bound on every intermediate history comes from the same
two polynomial bills for every input and every visit. -/
namespace WTAP.Frontier.Coupling
open WTAP.Time Trimming RowCalc Turing.MultiTapeTM

def controller (s : Purchase.Solver) (r : Context → Data) (c e : ℕ) (x : Context) : Tape :=
  History.pack (Trace.advance (share s r)) (Trace.bill c e ExactBatch.n ExactBatch.b)
    (x,Pay.prepare x (r x))

theorem controller_time {s : Purchase.Solver} {r : Context → Data} (c e : ℕ)
    (hs : ComputableInPolyTime s Offer.dataEnc Purchase.outputEnc)
    (hr : ComputableInPolyTime r contextEnc dataEnc) :
    ComputableInPolyTime (controller s r c e) contextEnc encBits := by
  have x := ComputableInPolyTime.id' (encIn := contextEnc)
  have a := Pay.prepare_time.comp (x.prod hr)
  have ht := Trace.advance_time (share_time hs hr)
  have hb := Trace.bill_time c e ExactBatch.n_time ExactBatch.b_time
  exact (History.pack_time ht hb).comp (x.prod a)

theorem controller_spec {s : Purchase.Solver} {r : Context → Data} {c e : ℕ}
    (hs : ExactLocal.Solves s) (hr : Valid r) (factor : Trace.FactorBound c e)
    (I : Input) (hI : Expand.Binary I) :
    SolvedIn I (185998001/100000000) (realOrder I) (Trace.parent I)
      (controller s r c e (context I.raw)) := by
  obtain ⟨Y,H,f⟩ := hr
  obtain ⟨sides,P,R,hrt⟩ := f I hI
  have hz := Pay.prepare_spec I hrt (Pay.exists_paid H R)
  have visit : Trace.Shares (share s r) ExactBatch.n ExactBatch.b I
      (Pay.prepare (context I.raw) (r (context I.raw))) g (Pay.gains I Y P) :=
    shares hs (r := r) hI R hrt hz
  have rate : (185998001/100000000 : ℝ) = g + 2 * μ := by norm_num [g,μ]
  rw [rate]
  exact Pay.packed H factor hz visit

/-- The mask rounder includes expansion and projection.  The original
tree may have arbitrary degree. -/
theorem rounder {r : Context → Data} (ht : ComputableInPolyTime r contextEnc dataEnc)
    (hr : Valid r) :
    ∃ f : Tape → Tape, ComputableInPolyTime f encBits encBits ∧
      Optimize.Rounds (185998001/100000000) f := by
  obtain ⟨s,hs,hsol⟩ := ExactLocal.solver_exists
  obtain ⟨c,e,hce⟩ := Trace.factors
  obtain ⟨time,spec⟩ := History.binary_cost (controller_time c e hs ht)
    (controller_spec hsol hr hce)
  exact ⟨_,Expand.lift_time time,Expand.lift_spec spec⟩

#print axioms controller_time
#print axioms controller_spec
#print axioms rounder
end WTAP.Frontier.Coupling
