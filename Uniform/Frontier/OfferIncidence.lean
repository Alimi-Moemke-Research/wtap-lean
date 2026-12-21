module

public import Uniform.Frontier.OfferCore
public import Uniform.Frontier.SeparatorSigned

@[expose] public section

/-!
The local separator sees the actual paths, with every original edge
in physical order. The extra columns encode the singleton augmentation.
-/
noncomputable section
namespace WTAP.Frontier.Offer
open WTAP.Time Trimming

variable (I : Input) (v : Raw.Vertices I)

def path (a : Sharing.Count I v) := Sharing.path I (Sharing.piece I v a)

theorem signed_spec (e f : Fin I.e) :
    signed (context I.raw,v.val) e.val f.val =
      Local.Signed.differences (Raw.tree I) v e f := by
  have hs : source (context I.raw).1 f.val = ((Raw.tree I).src f).val := source_eq I f
  simp only [signed,Selection.dest_eq,hs,Local.Signed.differences,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,Fin.val_inj,ne_eq]

theorem differences_spec :
    differences (context I.raw,v.val) = List.ofFn fun e =>
      List.ofFn (Local.Signed.differences (Raw.tree I) v e) := by
  have he : edges (context I.raw).1 = I.e := edges_eq I
  simp only [differences,he]
  exact Codec.tabulate fun e => Codec.tabulate (signed_spec I v e)

theorem incidence_spec :
    incidence (context I.raw,v.val) =
      List.ofFn fun a => Flow.mask (Equiv.refl _) (path I v a) := by
  have he : edges (context I.raw).1 = I.e := edges_eq I
  simp only [incidence,he,Sharing.fresh_spec,List.map_ofFn]
  apply congrArg List.ofFn
  funext a
  apply Codec.tabulate
  intro e
  apply Bool.eq_iff_iff.mpr
  exact (Events.fullBit_spec I (Sharing.piece I v a) e).trans (@decide_eq_true_iff _ _).symm

theorem singletons_spec (n : ℕ) :
    singletons n = List.ofFn fun e : Fin n => Flow.mask (Equiv.refl _) {e} := by
  apply Codec.tabulate
  intro e
  apply Codec.tabulate
  intro f
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Fin.val_inj,Equiv.refl_symm,Equiv.refl_apply,
    Finset.mem_singleton]

theorem split_labels {α : Type} {m n : ℕ} (f : Fin m ⊕ Fin n → α) :
    (List.ofFn fun i => f (finSumFinEquiv.symm i)) =
      (List.ofFn fun i => f (.inl i)) ++ (List.ofFn fun j => f (.inr j)) := by
  rw [List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext i
    exact congrArg f (finSumFinEquiv_symm_apply_castAdd i)
  · simp only [finSumFinEquiv_symm_apply_natAdd]

def matrix := Separator.encode (Local.augment (path I v))
  (Local.Signed.differences (Raw.tree I) v) finSumFinEquiv.symm (Equiv.refl _)

theorem sep_spec : sep (context I.raw,v.val) = matrix I v := by
  have he : edges (context I.raw).1 = I.e := edges_eq I
  simp only [sep,he,incidence_spec,singletons_spec,differences_spec,matrix,Separator.encode]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact (split_labels (fun a =>
    Flow.mask (Equiv.refl _) (Local.augment (path I v) a))).symm

#print axioms signed_spec
#print axioms incidence_spec
#print axioms sep_spec
end WTAP.Frontier.Offer
end
