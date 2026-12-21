module

public import Run.ExpandPack
public import Run.ExpandSpec

@[expose] public section

/-!
Lift any polynomial-time guarantee for binary rooted input to all trees.
The first l bits of the expanded mask encode the exact projection.
-/
namespace WTAP.Frontier.Expand
open Time Time.Selection.Rational Turing.MultiTapeTM ComputableInPolyTime Finset

def lift (f : Tape → Tape) (x : Tape) :=
  (f (convert x)).take (Raw.parse x).1.2.2.1

theorem lift_time {f : Tape → Tape} (hf : ComputableInPolyTime f encBits encBits) :
    ComputableInPolyTime (lift f) encBits encBits := by
  have xs := (bits_encList_polyTime encBool).1.comp (hf.comp convert_time)
  exact (bits_encList_polyTime encBool).2.comp
    (listTakeWithInput xs Raw.parse_time.fst'.snd'.snd'.fst')

noncomputable section
open scoped Classical

variable (I : Input) (c : Fin I.l → ℚ) (S : Finset (Fin (I.l + extra I)))

def project := univ.filter (fun i : Fin I.l => Fin.castAdd (extra I) i ∈ S)

theorem take_mask :
    (mask (outLab (I.l+extra I)) S).take I.l = mask (outLab I.l) (project I S) := by
  unfold mask
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,project,mem_filter,mem_univ,true_and]
  rfl

theorem project_safe (h : Undirected.Augments (expand I).T (expand I).ends S) :
    Undirected.Augments I.T I.ends (project I S) := by
  apply (Undirected.cover_iff I.tree I.ends _).mp
  have hfull : cover (routes I) S := (Undirected.cover_iff (expand I).tree (expand I).ends _).mpr h
  intro i
  obtain ⟨j,hj,hij⟩ := hfull (Fin.castAdd (extra I) i)
  cases j using Fin.addCases with
  | left j => exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,(old_path I i j).mp hij⟩
  | right j => exact (aux_path I i j hij).elim

theorem objective :
    ∑ i, (price I c i : ℝ) * (frac I i : ℝ) = ∑ i, (c i : ℝ) * (I.r i : ℝ) := by
  rw [Fin.sum_univ_add]
  simp [price,frac]

theorem selected :
    ∑ i ∈ S, (price I c i : ℝ) = ∑ i ∈ project I S, (c i : ℝ) := by
  have hs : ∑ i ∈ S, (price I c i : ℝ) =
      ∑ i, if i ∈ S then (price I c i : ℝ) else 0 := by
    rw [sum_ite_mem,univ_inter]
  rw [hs,Fin.sum_univ_add]
  simp [price,project,sum_filter]

theorem lift_spec {f : Tape → Tape} {β : ℝ} (h : Spec f β)
    (J : Input) (d : Fin J.l → ℚ) (hd : ∀ i, 0 ≤ d i) :
    Cost.Solution J β d (lift f (J.raw ++ encode d)) := by
  obtain ⟨U,hu,hA,hcost⟩ := h (expand J) (binary_expanded J) (price J d) (nonneg J d hd)
  refine ⟨project J U,?_,project_safe J U hA,?_⟩
  · rw [lift,convert_spec J d hd,Raw.parse_raw]
    exact (congrArg (List.take J.l) hu).trans (take_mask J U)
  · exact (selected J d U).symm.le.trans (hcost.trans_eq (congrArg (β * ·) (objective J d)))

#print axioms lift_time
#print axioms lift_spec
end
end WTAP.Frontier.Expand
