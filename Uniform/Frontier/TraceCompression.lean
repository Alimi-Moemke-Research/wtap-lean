module

public import Uniform.Frontier.TraceStep
public import Uniform.Frontier.Checked

@[expose] public section

/-!
The initial table has one empty outcome of unit mass. Reduction between
visits preserves the two statistics used by the trace. Every output
outcome belonged to the input support, so usage is preserved as well.
-/
namespace WTAP.Frontier.Trace
open WTAP.Time Trimming Turing.MultiTapeTM ComputableInPolyTime

def initial (x : Context) : Compress.Table := ([List.replicate x.2.2.length false],[1])

def compress (x : Context) (t : Compress.Table) :=
  Codec.checkedReduce (x.2.2.length,Events.paths x,t)

theorem count_time : ComputableInPolyTime (fun x : Context => x.2.2.length)
    contextEnc encUnary := (length_list rowEnc).comp (id' (encIn := contextEnc)).snd'.snd'

theorem initial_time : ComputableInPolyTime initial contextEnc Compress.tableEnc :=
  ((cons Compress.keyEnc).comp ((replicate count_time (const false)).prod (const []))).prod
    (const [1])

theorem compress_time {γ : Type} {src : γ ↪ Tape} {x : γ → Context} {t : γ → Compress.Table}
    (hx : ComputableInPolyTime x src contextEnc) (ht : ComputableInPolyTime t src Compress.tableEnc) :
    ComputableInPolyTime (fun z => compress (x z) (t z)) src Compress.tableEnc :=
  Codec.checkedReduce_time.comp ((count_time.comp hx).prod ((Events.paths_time.comp hx).prod ht))

variable (I : Input)

private theorem empty_view {X : Type} [Fintype X] (lab : Fin (Fintype.card X) ≃ X) :
    Nonempty (Codec.View lab (Law.empty X) ([List.replicate (Fintype.card X) false],[1])) := by
  let f : Fin 1 → ↥(Law.empty X).support := fun _ =>
    ⟨∅,Codec.mem_support.mpr (by simp [Law.empty])⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _,fun s => ⟨0,Subtype.ext ?_⟩⟩
    have hs := Codec.mem_support.mp s.property
    change (∅ : Finset X) = s.val
    by_contra hn
    simp [Law.empty,Ne.symm hn] at hs
  refine Codec.View.of_order (Equiv.ofBijective f hf) ?_ rfl ?_
  · change [List.replicate (Fintype.card X) false] = List.ofFn (fun _ : Fin 1 => mask lab ∅)
    simp [mask,List.ofFn_succ]
  · intro j
    have he : j = 0 := Subsingleton.elim _ _
    subst j
    change (([1] : List ℚ).getD 0 0 : ℝ) = (Law.empty X).p ∅
    simp [Law.empty]

theorem initial_spec :
    Nonempty (Codec.View (realOrder I) (Law.empty _) (initial (context I.raw))) := by
  rw [initial,Events.count_spec]
  exact empty_view _

theorem compress_spec {D : State I} {t : Compress.Table} (v : Codec.View (realOrder I) D t) :
    ∃ Q : State I, Nonempty (Codec.View (realOrder I) Q (compress (context I.raw) t)) ∧
      Preserved I D Q ∧ Q.support.card ≤ 1 + Fintype.card (RealPiece I) + I.e := by
  rw [compress,Events.count_spec,Events.paths_spec,
    Codec.checkedReduce_eq v.valid (Codec.rows_sized _ _ _) v.width]
  let rs := Codec.rows (realOrder I) (path I) (outLab I.e)
  obtain ⟨ht,sub,size,purch,miss⟩ := Masks.reduce_spec _ rs _ v.valid v.width
  obtain ⟨Q,⟨u⟩,inc⟩ := v.reconstruct _ sub ht.dim ht.mass ht.pos
  refine ⟨Q,⟨u⟩,⟨inc,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨i,rfl⟩ := (realOrder I).surjective x
    rw [← u.marg,← v.marg,purch _ i.isLt]
  · intro e
    have mem : Codec.incidence (realOrder I) (path I) e ∈ rs := by
      obtain ⟨j,rfl⟩ := (outLab I.e).surjective e
      exact List.mem_ofFn.mpr ⟨j,rfl⟩
    rw [← u.miss,← v.miss,miss _ mem]
  · rw [← u.card]
    simpa only [rs,Codec.rows,List.length_ofFn,Fintype.card_fin] using size

#print axioms initial_time
#print axioms initial_spec
#print axioms compress_time
#print axioms compress_spec
end WTAP.Frontier.Trace
