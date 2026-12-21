module

public import Uniform.Frontier.EventsSchedule
public import Uniform.Frontier.EventsGrid
public import Uniform.Frontier.Allocation

@[expose] public section

/-!
For a fixed LP solution the same four rational weights per real portion
explain the event lists at every visit. The direct machine below combines
the raw input parser, the solver and the event projection.
-/
namespace WTAP.Frontier.Events
open WTAP.Time ScheduleData Trimming Turing.MultiTapeTM ComputableInPolyTime

def machine (f : Context → List ℚ) (raw : Tape) (i : ℕ) :=
  let x := context raw
  visit x (f x) i

theorem visit_of_time {γ : Type} {src : γ ↪ Tape} {x : γ → Context} {xs : γ → List ℚ}
    {i : γ → ℕ} (hx : ComputableInPolyTime x src contextEnc)
    (hs : ComputableInPolyTime xs src Compress.wEnc) (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun z => visit (x z) (xs z) (i z)) src (encList Repair.eventEnc) :=
  visit_time.comp ((hx.prod hs).prod hi)

theorem machine_time {f : Context → List ℚ}
    (hf : ComputableInPolyTime f contextEnc Compress.wEnc) :
    ComputableInPolyTime (fun z : Tape × ℕ => machine f z.1 z.2)
      (encProd encBits encUnary) (encList Repair.eventEnc) := by
  have x := context_time.comp (fst encBits encUnary)
  have h : ComputableInPolyTime (fun z : Tape × ℕ => context z.1)
      (encProd encBits encUnary) contextEnc := x
  have y : ComputableInPolyTime (fun z : Tape × ℕ => f (context z.1))
      (encProd encBits encUnary) Compress.wEnc := hf.comp h
  exact visit_of_time h y (snd _ _)

def run (select : Context → Pricing) := machine (Allocation.run select)

variable {select : Context → Pricing}

theorem run_time (hs : ComputableInPolyTime select contextEnc pricingEnc) :
    ComputableInPolyTime (fun z : Tape × ℕ => run select z.1 z.2)
      (encProd encBits encUnary) (encList Repair.eventEnc) :=
  machine_time (Allocation.run_time hs)

variable (I : Input) (m : Schedule.Mode (Fin I.e))

theorem of_result {xs : List ℚ} (h : Allocation.Result I m xs) :
    ∃ w, Allocation.Paid I m w ∧
      ∀ i, visit (context I.raw) xs i = (order I i).map (event I w) := by
  obtain ⟨q,rfl,hq⟩ := h
  exact ⟨_,hq,visit_spec I q⟩

theorem machine_spec {f : Context → List ℚ}
    (h : Allocation.Result I m (f (context I.raw))) :
    ∃ w, Allocation.Paid I m w ∧
      ∀ i, machine f I.raw i = (order I i).map (event I w) :=
  of_result I m h

theorem run_spec (h : select (context I.raw) = pricing I m)
    (hm : m.allowed (Raw.tree I) (realCounts I)) :
    ∃ w, Allocation.Paid I m w ∧
      ∀ i, run select I.raw i = (order I i).map (event I w) :=
  machine_spec I m (f := Allocation.run select) (Allocation.run_spec I m h hm)

theorem elementary_spec :
    ∃ w, Allocation.Paid I .elementary w ∧
      ∀ i, run (fun _ => (false,[])) I.raw i = (order I i).map (event I w) :=
  run_spec I .elementary rfl trivial

theorem strong_spec :
    ∃ w, Allocation.Paid I (Selection.strongMode I) w ∧
      ∀ i, run Selection.select I.raw i = (order I i).map (event I w) :=
  run_spec I (Selection.strongMode I) (Selection.select_spec I) (Selection.strong_allowed I)

#print axioms run_time
#print axioms of_result
#print axioms elementary_spec
#print axioms strong_spec
end WTAP.Frontier.Events
