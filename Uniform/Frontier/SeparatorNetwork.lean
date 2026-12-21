module

public import Uniform.Frontier.SeparatorCodec

@[expose] public section

/-!
The binary graph supplied to the T-cut algorithm is exactly the graph
whose capacity realizes the odd-row evaluations. Links precede slacks
in the serialized edge table.
-/
noncomputable section
namespace WTAP.Frontier.Separator
open Finset WTAP.Local.Separation WTAP.Local.Signed WTAP.Time.Decomp

variable {E L : Type} {n : ℕ} [LinearOrder E] [Fintype E] [Fintype L] [DecidableEq L]
    (P : L → Finset E) (U : E → E → ℤ)
    (lab : Fin (Fintype.card L) ≃ L) (ed : Fin n ≃ E) (x : Data L)

def record (j : L ⊕ E) : Flow.Edge :=
  (((vertex ed ((network ed P U).ends j false)).val,
    (vertex ed ((network ed P U).ends j true)).val),weights P x j)

omit [DecidableEq L] in
theorem edge_spec (ha : Sparse univ (matrix P U)) (j : L ⊕ E) (w : ℤ)
    (hw : w.toNat = weights P x j) :
    edge (List.ofFn fun i => matrix P U j (ed i)) w = record P U ed x j := by
  simp only [edge,complete_spec,record,hw]
  exact Prod.ext (ends_spec ed _ (oddSet_small _ j ha)).1.symm rfl

omit [DecidableEq L] in
theorem linkEdge_spec (ha : Sparse univ (matrix P U)) (i : Fin (Fintype.card L)) :
    linkEdge (encode P U lab ed,vec lab x) i.val = record P U ed x (.inl (lab i)) := by
  rw [← edge_spec P U ed x ha _ (x (some (lab i))) rfl]
  simp only [linkEdge,encode,vec,List.map_ofFn,Function.comp_def]
  congr 1
  · congr 1
    funext j
    simp only [matrix,Sum.elim_inl]
    rw [← maskedSum_spec ed (P (lab i)) (U (ed j))]
    simp
  · simp

theorem slackEdge_spec (ha : Sparse univ (matrix P U)) (i : Fin n) :
    slackEdge (encode P U lab ed,vec lab x) i.val = record P U ed x (.inr (ed i)) := by
  rw [← edge_spec P U ed x ha _ (slack P x (ed i)) rfl]
  rw [slackEdge,cover_spec,Active.dot_spec]
  simp only [encode,column_spec,List.map_ofFn,Function.comp_def]
  rfl

omit [DecidableEq L] [LinearOrder E] [Fintype E] in
theorem labels_spec {α : Type} (f : L ⊕ E → α) :
    (List.ofFn fun i => f ((labels lab ed).symm i)) =
      (List.ofFn fun i => f (.inl (lab i))) ++ List.ofFn fun i => f (.inr (ed i)) := by
  rw [List.ofFn_add]
  have hl (i : Fin (Fintype.card L)) :
      (labels lab ed).symm (Fin.castAdd n i) = .inl (lab i) := by
    simp [labels]
  have hr (i : Fin n) :
      (labels lab ed).symm (Fin.natAdd (Fintype.card L) i) = .inr (ed i) := by
    simp [labels]
  congr 1
  · congr 1
    funext i
    exact congrArg f (hl i)
  · simp only [hr]

theorem graph_spec (ha : Sparse univ (matrix P U)) :
    graph (encode P U lab ed,vec lab x) =
      (Flow.encode (network ed P U) (weights P x) (vertex ed) (labels lab ed),
        Flow.mask (vertex ed) (network ed P U).terminals) := by
  apply Prod.ext
  · change (n+1,(List.range (encode P U lab ed).2.1.length).map
        (linkEdge (encode P U lab ed,vec lab x)) ++
        (List.range n).map (slackEdge (encode P U lab ed,vec lab x))) =
       (n+1,List.ofFn fun i => record P U ed x ((labels lab ed).symm i))
    rw [labels_spec,show (encode P U lab ed).2.1.length = Fintype.card L from List.length_ofFn]
    exact Prod.ext rfl (congrArg₂ List.append
      (Codec.tabulate (linkEdge_spec P U lab ed x ha))
      (Codec.tabulate (slackEdge_spec P U lab ed x ha)))
  · change complete ((List.ofFn fun i => List.ofFn fun j => U (ed i) (ed j)).map List.sum) =
        Flow.mask (vertex ed) (extend (oddSet (rhs U)))
    rw [← complete_spec,List.map_ofFn]
    congr 2
    funext i
    simp only [Function.comp_apply,List.sum_ofFn,rhs]
    exact ed.sum_comp (U (ed i))

#print axioms graph_spec
end WTAP.Frontier.Separator
