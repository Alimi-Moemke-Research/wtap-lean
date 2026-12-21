module

public import Uniform.Frontier.RepairBatch
public import Uniform.Frontier.RepairTime

@[expose] public section

/-!
Cost of folding the bounded repair step over the list of events.
-/
namespace WTAP.Frontier.Repair
open WTAP.Time Compress Turing.MultiTapeTM ComputableInPolyTime

theorem encoded_time {α : Type} (enc : α ↪ Tape) :
    ComputableInPolyTime (fun x => (enc x).length) enc encUnary := by
  have h : ComputableInPolyTime (fun x => enc x) enc encBits := .of_eq fun _ => rfl
  exact (length encBool).comp h

theorem cap_time : ComputableInPolyTime (fun z : ℕ × ℕ × ℕ => cap z.1 z.2.1 z.2.2)
    (encProd encUnary (encProd encUnary encUnary)) encUnary := by
  have z := id' (encIn := encProd encUnary (encProd encUnary encUnary))
  have n := z.fst'
  have k := z.snd'.fst'
  have w := z.snd'.snd'
  have kb := unary_add' (unary_mul' (const 2) k) (const 1)
  have wb := unary_add' (unary_mul' (const 3) (unary_add' w (const 1))) (const 3)
  exact unary_add' (unary_add' (unary_mul' (const 2) (unary_mul' n kb)) (const 1))
    (unary_mul' n (unary_add' (unary_mul' (const 2) wb) (const 1)))

variable {γ : Type} {src : γ ↪ Tape} {rs : γ → List Tape} {es : γ → List Event} {t : γ → Table}

theorem limit_time (he : ComputableInPolyTime es src eventsEnc)
    (ht : ComputableInPolyTime t src tableEnc) :
    ComputableInPolyTime (fun x => limit (t x) (es x)) src encUnary := by
  have n := unary_add' ((length_list keyEnc).comp ht.fst') ((length_list eventEnc).comp he)
  have k := (encoded_time keysEnc).comp ht.fst'
  have ws := (map (id' (encIn := eventEnc)).snd'.snd').comp he
  have w := (encoded_time wEnc).comp ((listAppend encRat).comp (ht.snd'.prod ws))
  exact cap_time.comp (n.prod (k.prod w))

abbrev parEnc := encProd keysEnc encUnary

theorem advance_time : ComputableInPolyTime
    (fun z : ((List Tape × ℕ) × Table) × Event => advance z.1.1.1 z.1.1.2 z.1.2 z.2)
    (encProd (encProd parEnc tableEnc) eventEnc) tableEnc := by
  have p := fst (encProd parEnc tableEnc) eventEnc
  have u := step_time p.fst'.fst' (snd _ _) p.snd'
  exact (unary_le.comp (((encoded_time tableEnc).comp u).prod p.fst'.snd')).ite u p.snd'

private theorem unary_bound {f : γ → ℕ} (h : ComputableInPolyTime f src encUnary) :
    PolyBounded (fun x => (src x).length) f := by
  simpa only [encUnary_apply,List.length_replicate] using h.polyBounded_length

private theorem loop_time (f : List Tape → ℕ → Table → Event → Table)
    (hf : ComputableInPolyTime
      (fun z : ((List Tape × ℕ) × Table) × Event => f z.1.1.1 z.1.1.2 z.1.2 z.2)
      (encProd (encProd parEnc tableEnc) eventEnc) tableEnc)
    (hbnd : ∀ rs b es t,
      (tableEnc (List.foldl (f rs b) t es)).length ≤ b + (tableEnc t).length)
    {b : γ → ℕ} (hr : ComputableInPolyTime rs src keysEnc)
    (he : ComputableInPolyTime es src eventsEnc) (ht : ComputableInPolyTime t src tableEnc)
    (hb : ComputableInPolyTime b src encUnary) :
    ComputableInPolyTime (fun x => (es x).foldl (f (rs x) (b x)) (t x)) src tableEnc := by
  have total : ComputableInPolyTime (fun x => b x + (tableEnc (t x)).length) src encUnary :=
    unary_add' hb ((encoded_time tableEnc).comp ht)
  exact foldlWith (encA := eventEnc) (encB := tableEnc) (encL := eventsEnc)
    (encP := parEnc) (step := fun z : List Tape × ℕ => f z.1 z.2)
    (hr.prod hb) he ht hf (unary_bound total)
    (fun x i _ => hbnd (rs x) (b x) ((es x).take i) (t x))

theorem batch_time (hr : ComputableInPolyTime rs src keysEnc)
    (he : ComputableInPolyTime es src eventsEnc) (ht : ComputableInPolyTime t src tableEnc) :
    ComputableInPolyTime (fun x => batch (rs x) (es x) (t x)) src tableEnc := by
  exact loop_time advance advance_time loop_size hr he ht (limit_time he ht)

#print axioms batch_time
end WTAP.Frontier.Repair
