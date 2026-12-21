module

public import Uniform.Frontier.OfferGrid
public import Uniform.Frontier.OfferIncidence
public import Uniform.Frontier.OfferTime
public import Uniform.Frontier.RealJoint

@[expose] public section

/-!
Semantic local inputs for the fresh portions of a visit, indexed by the
actual marked law. The local sparsity condition follows from common birth.
-/
noncomputable section
namespace WTAP.Frontier.Offer
open WTAP.Time Trimming

variable (I : Input) (v : Raw.Vertices I)

def dimension := 1 + (Sharing.freshList I v).length + I.e

theorem dimension_eq :
    dimension I v = 1 + Fintype.card (Sharing.Count I v) + Fintype.card (Fin I.e) := by
  simp only [Sharing.Count,dimension,Fintype.card_fin]

theorem sparse : Local.Signed.Sparse Finset.univ
    (Local.Signed.matrix (Local.augment (path I v)) (Local.Signed.differences (Raw.tree I) v)) :=
  Local.Signed.sparse_at_apex v (Events.pieceArms I) (Sharing.piece I v)
    (fun a => (Sharing.freshOrder I v a).property)

theorem path_eq : path I v = JointBuy.paths (Sharing.freshOrder I v) := rfl

theorem budget_eq (marks : MarksAt I v) :
    budget I v marks = JointBuy.query (Sharing.freshOrder I v) marks := rfl

def semantic (marks : MarksAt I v) : Data :=
  (matrix I v,scale I,dimension I v,(scale I).size,List.ofFn (numerator I v marks))

theorem query_spec (c : Marks.Tagged) (marks : MarksAt I v)
    (h : c.2.2 = List.ofFn fun a => (marks a).val) :
    query (context I.raw,v.val) c = semantic I v marks := by
  have he : edges (context I.raw).1 = I.e := edges_eq I
  rw [query,sep_spec,grid_spec,h,costs_spec,Sharing.fresh_spec,List.length_ofFn,he]
  rfl

section
variable {n d : ℕ} {x : Fin n → ℕ} {k l : Sharing.Count I v → Fin n → ℕ}
    {q : Sharing.Count I v → Fin n → Fin 24 → ℕ} (hd : 0 < d) (hx : ∑ i, x i = d)
    (hv : ∀ a, Placement.Valid d x (k a) (l a) (Sharing.profile I v a) (q a))

theorem query_marked (i : Marks.Index x q) :
    query (context I.raw,v.val) (Marks.read x q i) =
      semantic I v ((Marks.law24 hd hx hv).out i).2 :=
  query_spec I v _ _ (Marks.read_spec hd hx hv i).2.2

theorem issued_spec {t : Compress.Table}
    (ht : Sharing.tickets (context I.raw,v.val,d,t) = List.ofFn fun j =>
      Marks.read x q (Marks.order x q j)) :
    issued (context I.raw,v.val,d,t) = List.ofFn fun j =>
      let i := Marks.order x q j
      (Marks.read x q i,semantic I v ((Marks.law24 hd hx hv).out i).2) := by
  rw [issued,ht,List.map_ofFn]
  exact congrArg List.ofFn (funext fun j =>
    Prod.ext rfl (query_marked I v hd hx hv (Marks.order x q j)))

end

#print axioms sparse
#print axioms query_spec
#print axioms issued_spec
end WTAP.Frontier.Offer
end
