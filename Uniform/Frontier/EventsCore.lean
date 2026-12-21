module

public import Uniform.Frontier.Repair
public import Uniform.Frontier.LPTime

@[expose] public section


/-!
Prepare the visit list from the computed portion table. Attach the
physical piece index to each of its four slots, in LP column order.
Zipping with the rational solution drops the trailing slack variables.
The two full-arm masks also supply the incidence rows used for repair.
-/
namespace WTAP.Frontier.Events
open WTAP.Time ScheduleData Trimming Turing.MultiTapeTM ComputableInPolyTime

def fullBit (r : Row) (e : ℕ) : Bool :=
  r.2.2.1.2.getD e false || r.2.2.2.1.2.getD e false

def paths (x : Context) : List Tape :=
  (List.range (edges x.1)).map fun e => x.2.2.map fun r => fullBit r e

def births (x : Context) := x.2.2.map fun r => r.2.2.1.1
def birth (x : Context) (p : ℕ) := (births x).getD p 0

abbrev Ticket := ℕ × Slot
abbrev ticketEnc := encProd encUnary slotEnc
abbrev timedEnc := encProd encUnary Repair.eventEnc

def tickets (x : Context) : List Ticket :=
  x.2.2.zipIdx.flatMap fun r => (slots r.1).map fun s => (r.2,s)

def attach (z : Ticket × ℚ) : ℕ × Repair.Event := (z.1.2.1,z.1.1,z.1.2.2,z.2)

def queue (x : Context) (xs : List ℚ) := ((tickets x).zip xs).map attach

def visit (x : Context) (xs : List ℚ) (i : ℕ) :=
  ((queue x xs).filter fun z => decide (z.1 = i)).map Prod.snd

theorem paths_time : ComputableInPolyTime paths contextEnc Compress.keysEnc := by
  have x := fst contextEnc encUnary
  have e := (snd contextEnc encUnary).comp (fst _ rowEnc)
  have r := (snd (encProd contextEnc encUnary) rowEnc).snd'.snd'
  have l := listGetDWithInput r.fst'.snd' e false
  have t := listGetDWithInput r.snd'.fst'.snd' e false
  exact listTabulate (g := fun z : Context => fun i => z.2.2.map fun a => fullBit a i)
    (edges_time (id' (encIn := contextEnc)).fst')
    (mapWithInput (f := fun z : Context × ℕ => fun a => fullBit a z.2) x.snd'.snd' (bool_or.comp (l.prod t)))

theorem births_time : ComputableInPolyTime births contextEnc (encList encUnary) :=
  ((id' (encIn := rowEnc)).snd'.snd'.fst'.fst'.map).comp (id' (encIn := contextEnc)).snd'.snd'

theorem birth_time : ComputableInPolyTime (fun z : Context × ℕ => birth z.1 z.2)
    (encProd contextEnc encUnary) encUnary :=
  listGetDWithInput (births_time.comp (fst _ _)) (snd _ _) 0

theorem tickets_time : ComputableInPolyTime tickets contextEnc (encList ticketEnc) := by
  have z := (zipIdx rowEnc).comp (id' (encIn := contextEnc)).snd'.snd'
  have r := snd contextEnc (encProd rowEnc encUnary)
  exact flatMapWithInput (f := fun _ q => (slots q.1).map fun s => (q.2,s)) z
    (mapWithInput (f := fun w s => (w.2.2,s)) (slots_time.comp r.fst')
      ((r.snd'.comp (fst _ _)).prod (snd _ _)))

theorem queue_time : ComputableInPolyTime (fun z : Context × List ℚ => queue z.1 z.2)
    (encProd contextEnc Compress.wEnc) (encList timedEnc) := by
  have a := id' (encIn := encProd ticketEnc encRat)
  have h : ComputableInPolyTime attach (encProd ticketEnc encRat) timedEnc :=
    a.fst'.snd'.fst'.prod (a.fst'.fst'.prod (a.fst'.snd'.snd'.prod a.snd'))
  exact h.map.comp ((zip ticketEnc encRat).comp
    ((tickets_time.comp (fst _ _)).prod (snd _ _)))

theorem visit_time :
    ComputableInPolyTime (fun z : (Context × List ℚ) × ℕ => visit z.1.1 z.1.2 z.2)
      (encProd (encProd contextEnc Compress.wEnc) encUnary) (encList Repair.eventEnc) := by
  have i := snd (encProd contextEnc Compress.wEnc) encUnary
  have h := filterWithInput (test := fun z a => decide (a.1 = z.2))
    (queue_time.comp (fst _ encUnary))
    ((snd _ timedEnc).fst'.decide_eq' (i.comp (fst _ _)))
  exact (snd encUnary Repair.eventEnc).map.comp h

#print axioms paths_time
#print axioms birth_time
#print axioms visit_time
end WTAP.Frontier.Events
