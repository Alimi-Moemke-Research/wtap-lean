module

public import Uniform.Frontier.Fresh
public import Uniform.Frontier.RepairTime
public import Uniform.Frontier.MarksPlacement
public import Uniform.Frontier.EncodeTime

@[expose] public section

/-!
Run the two rankings and the mark refinement directly on a visit state.
The denominator is the current law grid, including a factor of 24.
-/
namespace WTAP.Frontier.Sharing
open WTAP.Time Trimming Turing.MultiTapeTM ComputableInPolyTime

abbrev Job := Context × ℕ × ℕ × Compress.Table
abbrev jobEnc := encProd contextEnc (encProd encUnary (encProd encNat Compress.tableEnc))

def request (z : Job) (r : Item) : Marks.Request :=
  let rank := fun j => Repair.priority (Events.paths z.1) (Profiles.maskOf r.1 j) z.2.2.2.1
  (rank false,rank true,Profiles.pair z.1 r.1)

def input (z : Job) : Marks.Problem :=
  (z.2.2.1,z.2.2.2.2.map (Codec.numerator z.2.2.1),(fresh z.1 z.2.1).map (request z))

def mark := Marks.program ∘ input

theorem request_time : ComputableInPolyTime (fun z : Job × Item => request z.1 z.2)
    (encProd jobEnc itemEnc) Marks.requestEnc := by
  have x := fst jobEnc itemEnc
  have y := (snd jobEnc itemEnc).fst'
  have r := Events.paths_time.comp x.fst'
  have t := x.snd'.snd'.snd'
  have a := Repair.priority_time r y.snd'.snd'.fst'.snd' t
  have b := Repair.priority_time r y.snd'.snd'.snd'.fst'.snd' t
  exact a.prod (b.prod (Profiles.pair_time.comp (x.fst'.prod y)))

theorem input_time : ComputableInPolyTime input jobEnc Marks.problemEnc := by
  have z := id' (encIn := jobEnc)
  have f := fresh_time.comp (z.fst'.prod z.snd'.fst')
  have d := z.snd'.snd'.fst'
  have w := mapWithInput (f := fun z => Codec.numerator z.2.2.1) z.snd'.snd'.snd'.snd'
    (Codec.numerator_time (d.comp (fst _ encRat)) (snd _ _))
  exact d.prod (w.prod (mapWithInput (f := request) f request_time))

theorem mark_time : ComputableInPolyTime mark jobEnc (encList (encList Marks.cellEnc)) :=
  Marks.program_time.comp input_time

#print axioms mark_time
end WTAP.Frontier.Sharing
