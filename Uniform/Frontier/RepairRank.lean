module

public import Uniform.Frontier.Repair
public import Uniform.Frontier.RealRepairTransfer

@[expose] public section

/-!
The bit computation only ranks atoms in the support. Its mathematical
extension places every other subset after all of the positive atoms.
This extension is used solely to identify the prefix transfer.
-/
noncomputable section
namespace WTAP.Frontier.Repair
open WTAP.Time Compress Finset
open scoped Classical

variable {X E : Type} [Fintype X] [Fintype E]
    {lab : Fin (Fintype.card X) ≃ X} {D : Law X} {t : Table}
    (v : Codec.View lab D t) (path : X → Finset E) (seg : Finset E)
    (edges : Fin (Fintype.card E) ≃ E)

def score (s : Finset X) := (seg.filter (covered path s)).card

theorem hits_eq (lab : Fin (Fintype.card X) ≃ X) (s : Finset X) :
    hits (Codec.rows lab path edges) (mask edges seg) (mask lab s) = score path seg s := by
  have eq : List.range (Fintype.card E) = List.ofFn (@Fin.val (Fintype.card E)) := by
    simpa using (Codec.tabulate (n := Fintype.card E) (f := id) (g := Fin.val) (fun _ => rfl))
  rw [hits,Codec.rows,List.length_ofFn,eq,← List.countP_eq_length_filter,List.countP_ofFn]
  have fs : seg.filter (covered path s) = univ.filter (fun e => e ∈ seg ∧ covered path s e) := by ext; simp
  rw [score,fs,Finset.card_filter,Finset.card_filter,← Equiv.sum_comp edges]
  apply sum_congr rfl
  intro j _
  rw [show mask edges seg = List.ofFn (fun j => decide (edges j ∈ seg)) from rfl]
  simp only [Raw.tab_get,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Codec.hit]

def ratings (i : Fin D.support.card) := score path seg (v.order i).val

def rank (s : Finset X) :=
  if h : s ∈ D.support then Root.number (ratings v path seg) (v.order.symm ⟨s,h⟩)
  else D.support.card + (Fintype.equivFin (Finset X) s).val

section
omit [Fintype E]

theorem rank_idx (i : Fin D.support.card) :
    rank v path seg (v.order i).val = Root.number (ratings v path seg) i := by
  simp [rank,(v.order i).property]

theorem rank_pos (s u : Finset X) (hs : 0 < D.p s)
    (hr : rank v path seg u < rank v path seg s) : 0 < D.p u := by
  by_contra hn
  rw [rank,rank,dite_eq_right (mt Codec.mem_support.mp hn),
    dite_eq_left (Codec.mem_support.mpr hs)] at hr
  have h := Root.number_lt (ratings v path seg) (v.order.symm ⟨s,Codec.mem_support.mpr hs⟩)
  rw [Fintype.card_fin] at h
  omega

theorem rank_mono (s u : Finset X) (hs : 0 < D.p s) (hu : 0 < D.p u)
    (h : score path seg s < score path seg u) : rank v path seg s < rank v path seg u := by
  rw [rank,rank,dite_eq_left (Codec.mem_support.mpr hs),dite_eq_left (Codec.mem_support.mpr hu)]
  apply Root.number_mono
  left
  simpa only [ratings,Equiv.apply_symm_apply] using h

theorem rank_inj : Function.Injective (rank v path seg) := by
  intro s u h
  unfold rank at h
  split_ifs at h with hs hu hu
  · have eq := (Root.bijective (ratings v path seg)).1 (Fin.ext h)
    exact congrArg Subtype.val (v.order.symm.injective eq)
  · have ht := Root.number_lt (ratings v path seg) (v.order.symm ⟨s,hs⟩)
    rw [Fintype.card_fin] at ht
    omega
  · have ht := Root.number_lt (ratings v path seg) (v.order.symm ⟨u,hu⟩)
    rw [Fintype.card_fin] at ht
    omega
  · exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel h))

end

theorem priority_eq (i : Fin D.support.card) :
    (priority (Codec.rows lab path edges) (mask edges seg) t.1).getD i.val 0 =
      rank v path seg (v.order i).val := by
  have h : t.1.map (hits (Codec.rows lab path edges) (mask edges seg)) =
      List.ofFn (ratings v path seg) := by
    rw [v.keys,List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => hits_eq path seg edges lab (v.order j).val)
  rw [priority,h,Raw.ranks_spec,Raw.tab_get,rank_idx]

#print axioms priority_eq
end WTAP.Frontier.Repair
end
