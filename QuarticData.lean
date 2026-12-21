module
public import QuarticCore

/-! # Exact data for the quartic potential

Each cell gives a right endpoint and two tangent locations. The preceding
cell supplies the left endpoint, with a prescribed starting point for the
first cell. The derivative test ignores the tangent locations.

The two arguments of the envelope are Y(r) for q = 0 and Z(r) for q = r.
The first lies above one half. The second crosses one half between
0.436043 and 0.436044. The two ranges overlap to cover the crossing.

On the upper half, one reflected line per cell suffices. The derivative
test uses five cells and the equal-mass test eight. On the lower half,
the equal-mass test covers every one of the nine lines, using a total
of twenty-four cells. Lean's kernel evaluates every integer test. -/
@[expose] public section
namespace WTAP.Quartic
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

structure Cell where
  stop : ℤ
  loc : Ramp

def partition (p : Ramp → Cell → Bool) (endPt : ℤ) : ℤ → List Cell → Bool
  | _, [] => false
  | start, c :: cs =>
    p ⟨start,c.stop⟩ c && (decide (endPt ≤ c.stop) || partition p endPt c.stop cs)

theorem locate {p : Ramp → Cell → Bool} {start endPt : ℤ} {cs : List Cell}
    (h : partition p endPt start cs = true)
    (r : ℝ) (hl : (start:ℝ)/1000000 ≤ r) (hu : r ≤ (endPt:ℝ)/1000000) :
    ∃ I c, p I c = true ∧ (I.l:ℝ)/1000000 ≤ r ∧ r ≤ (I.h:ℝ)/1000000 := by
  induction cs generalizing start with
  | nil => simp [partition] at h
  | cons c cs ih =>
    obtain ⟨ht,hd⟩ := Bool.and_eq_true_iff.mp h
    rcases le_total r ((c.stop:ℝ)/1000000) with hle|hge
    · exact ⟨⟨start,c.stop⟩,c,ht,hl,hle⟩
    rcases Bool.or_eq_true_iff.mp hd with he|hnext
    · have h' : (endPt:ℝ) ≤ c.stop := by exact_mod_cast of_decide_eq_true he
      exact ⟨⟨start,c.stop⟩,c,ht,hl,by dsimp; linarith⟩
    exact ih hnext hge

def cells0 : List Cell := [
  ⟨808400,⟨436043,1000000⟩⟩,
  ⟨1000000,⟨1000000,1000000⟩⟩]

def cells1 : List Cell := [
  ⟨778900,⟨436043,1000000⟩⟩,
  ⟨1000000,⟨1000000,1000000⟩⟩]

def cells2 : List Cell := [
  ⟨753800,⟨436043,1000000⟩⟩,
  ⟨812700,⟨1000000,1000000⟩⟩,
  ⟨1000000,⟨1000000,1000000⟩⟩]

def cells3 : List Cell := [
  ⟨707800,⟨436043,1000000⟩⟩,
  ⟨744000,⟨1000000,1000000⟩⟩,
  ⟨1000000,⟨1000000,1000000⟩⟩]

def cells4 : List Cell := [
  ⟨684800,⟨596048,1000000⟩⟩,
  ⟨734800,⟨1000000,1000000⟩⟩,
  ⟨1000000,⟨1000000,1000000⟩⟩]

def cells5 : List Cell := [
  ⟨678200,⟨644191,1000000⟩⟩,
  ⟨740400,⟨1000000,1000000⟩⟩,
  ⟨1000000,⟨1000000,1000000⟩⟩]

def cells6 : List Cell := [
  ⟨641600,⟨760067,1000000⟩⟩,
  ⟨1000000,⟨1000000,1000000⟩⟩]

def cells7 : List Cell := [
  ⟨573600,⟨805984,953036⟩⟩,
  ⟨674300,⟨953036,1000000⟩⟩,
  ⟨1000000,⟨1000000,1000000⟩⟩]

def cells8 : List Cell := [
  ⟨481500,⟨824069,871853⟩⟩,
  ⟨563100,⟨871853,940814⟩⟩,
  ⟨1000000,⟨940814,1000000⟩⟩]

/-- The lower half of the envelope uses the minimum of these nine lines.
Each is paired with its own subdivision of the source interval. -/
def lines : List (Line × List Cell) := [
  (⟨1354597,0⟩, cells0),
  (⟨1094566,35104⟩, cells1),
  (⟨936088,62045⟩, cells2),
  (⟨785170,90720⟩, cells3),
  (⟨631011,124635⟩, cells4),
  (⟨591261,134374⟩, cells5),
  (⟨475815,165544⟩, cells6),
  (⟨403309,189108⟩, cells7),
  (⟨348180,211160⟩, cells8)]

def zeroCells : List Cell := [
  ⟨213100,⟨0,0⟩⟩,
  ⟨266000,⟨0,0⟩⟩,
  ⟨306800,⟨0,0⟩⟩,
  ⟨404300,⟨0,0⟩⟩,
  ⟨1000000,⟨0,0⟩⟩]

def zeroLine (c : Cell) : Line :=
  if c.stop = 213100 then ⟨1354597,0⟩ else
  if c.stop = 266000 then ⟨1094566,35104⟩ else
  if c.stop = 306800 then ⟨936088,62045⟩ else
  if c.stop = 404300 then ⟨785170,90720⟩ else
  ⟨475815,165544⟩

def equalCells : List Cell := [
  ⟨129700,⟨0,262117⟩⟩,
  ⟨179400,⟨258433,357244⟩⟩,
  ⟨208200,⟨356761,415840⟩⟩,
  ⟨225400,⟨414691,452935⟩⟩,
  ⟨294100,⟨451433,603493⟩⟩,
  ⟨355200,⟨595022,717507⟩⟩,
  ⟨427300,⟨713867,813859⟩⟩,
  ⟨436044,⟨813859,824070⟩⟩]

def equalLine (c : Cell) : Line :=
  if c.stop = 129700 then ⟨1354597,0⟩ else
  if c.stop = 179400 then ⟨785170,90720⟩ else
  if c.stop = 208200 then ⟨631011,124635⟩ else
  if c.stop = 225400 then ⟨591261,134374⟩ else
  if c.stop = 294100 then ⟨475815,165544⟩ else
  if c.stop = 355200 then ⟨403309,189108⟩ else
  ⟨348180,211160⟩

def active (L : Line) := L ∈ lines.map Prod.fst

instance (L : Line) : Decidable (active L) := by unfold active; infer_instance

def zeroTest (I : Ramp) (c : Cell) :=
  decide (active (zeroLine c)) && test (dSample (zeroLine c).dual I)

def equalTest (I : Ramp) (c : Cell) :=
  decide (active (equalLine c)) && good (equalLine c).dual I c.loc

def lowerTest (item : Line × List Cell) :=
  partition (fun I c => good item.1 I c.loc) 1000000 436043 item.2

theorem zeroOK : partition zeroTest 1000000 0 zeroCells = true := by decide +kernel
theorem equalOK : partition equalTest 436044 0 equalCells = true := by decide +kernel
theorem lowerOK : lines.all lowerTest = true := by decide +kernel

#print axioms zeroOK
#print axioms equalOK
#print axioms lowerOK

end WTAP.Quartic
