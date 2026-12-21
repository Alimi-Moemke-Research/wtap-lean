module

public import Uniform.Frontier.TraceRepair
public import Uniform.Frontier.TraceGrid
public import Uniform.Frontier.HistoryCore
public import Uniform.Frontier.Sharing

@[expose] public section

/-!
One complete executable visit, parametrized only by the procedure for
the shared purchase. The allocation grid already carries the 24 bins.
Its product with the incoming common denominator suffices to mark both
the old law and all scheduled repairs.
-/
namespace WTAP.Frontier.Trace
open WTAP.Time Trimming Turing.MultiTapeTM ComputableInPolyTime

def denominator (z : Allocation.Prepared) (t : Compress.Table) :=
  z.1 * Codec.common t.2

def job (x : Context) (z : Allocation.Prepared) (i : ℕ) (t : Compress.Table) :
    Sharing.Job := (x,i,denominator z t,t)

def advance (f : Sharing.Job → Compress.Table) : History.Visit :=
  fun x z i t => compress x (repair x z.2 i (f (job x z i t)))

theorem job_time :
    ComputableInPolyTime (fun a : History.Args => job a.1 a.2.1 a.2.2.1 a.2.2.2)
      History.argsEnc Sharing.jobEnc := by
  have a := id' (encIn := History.argsEnc)
  have t := a.snd'.snd'.snd'
  have d := binary_mul' a.snd'.fst'.fst' (Codec.common_time.comp t.snd')
  exact a.fst'.prod (a.snd'.snd'.fst'.prod (d.prod t))

theorem advance_time {f : Sharing.Job → Compress.Table}
    (h : ComputableInPolyTime f Sharing.jobEnc Compress.tableEnc) :
    History.Fast (advance f) := by
  have a := id' (encIn := History.argsEnc)
  exact compress_time a.fst' (repair_time a.fst' a.snd'.fst'.snd' a.snd'.snd'.fst'
    (h.comp job_time))

variable {I : Input} {z : Allocation.Prepared} {m : Schedule.Mode (Fin I.e)}
    (hz : Allocation.Cleared I m z) (t : Compress.Table)

include hz in
theorem denominator_pos : 0 < denominator z t :=
  Nat.mul_pos hz.positive (Codec.common_pos _)

theorem allocation_dvd : z.1 ∣ denominator z t := dvd_mul_right _ _

include hz in
theorem denominator_bins : 24 ∣ denominator z t := hz.bins.trans (allocation_dvd t)

theorem incoming_grid : OnGrid (denominator z t) t.2 :=
  grid_of_dvd ((Codec.common_dvd _ _).mp (dvd_mul_left _ _))

include hz in
theorem denominator_width :
    digits (denominator z t) ≤ digits (Codec.common t.2) + digits z.1 := by
  rw [Nat.add_comm]
  exact digits_mul hz.positive (Codec.common_pos _)

/-- Only the factor and support bounds may be charged to this visit.
Both must be computed from the fixed input and allocation. -/
def SharedBound (n b d : ℕ) (u : Compress.Table) : Prop :=
  u.1.length ≤ n ∧ ∃ k : ℕ, 0 < k ∧ k ≤ 2^b ∧ OnGrid (d*k) u.2

def Shares (f : Sharing.Job → Compress.Table) (n b : History.Bill)
    (I : Input) (z : Allocation.Prepared) (g : ℝ) (Φ : Gain I) : Prop :=
  ∀ {i : ℕ} {D : State I} {t : Compress.Table},
    i < I.N → Codec.View (realOrder I) D t → Uses D (allow I i) →
    D.support.card ≤ 1 + Fintype.card (RealPiece I) + I.e →
    let x := context I.raw
    let u := f (job x z i t)
    SharedBound (n x z) (b x z) (denominator z t) u ∧
      ∃ V : State I, Nonempty (Codec.View (realOrder I) V u) ∧ Shared I g Φ i D V

def bill (c e : ℕ) (n b : History.Bill) : History.Bill :=
  fun x z => digits z.1 + b x z +
    Codec.extraBits c e x.2.2.length (edges x.1) (n x z + z.2.length)

#print axioms advance_time
#print axioms denominator_width
end WTAP.Frontier.Trace
