module

public import Uniform.Frontier.RepairLimit
public import Uniform.Frontier.RealBatch

@[expose] public section

/-!
Semantic correctness of the bounded repair fold. Only the logical
event indices must be distinct. Two different purchases with the
same encoded triple are both processed and both charged.
-/
noncomputable section
namespace WTAP.Frontier.Repair
open WTAP.Time Compress Finset
open scoped Classical

variable {X E I : Type} [Fintype X] [Fintype E]
    {lab : Fin (Fintype.card X) ≃ X} {D : Law X} {t : Table}
    {path : X → Finset E} {allowed : Finset X}
    (edges : Fin (Fintype.card E) ≃ E)
    (label : I → X) (seg : I → Finset E) (x : I → ℚ)

def encode (lab : Fin (Fintype.card X) ≃ X) (edges : Fin (Fintype.card E) ≃ E)
    (label : I → X) (seg : I → Finset E) (x : I → ℚ) (i : I) : Event :=
  ((lab.symm (label i)).val,mask edges (seg i),x i)

def Achieved (lab : Fin (Fintype.card X) ≃ X) (D : Law X)
    (path : X → Finset E) (allowed : Finset X) (label : I → X)
    (seg : I → Finset E) (x : I → ℚ) (ys : List I) (u : Table) :=
  ∃ Q : Law X, Nonempty (Codec.View lab Q u) ∧ Uses Q allowed ∧
    (∀ j, Q.marg j ≤ D.marg j + charge label (fun i => (x i : ℝ)) ys.toFinset j) ∧
    (∀ e, Q.miss path e ≤ D.miss path e) ∧
    ∀ e, Q.miss path e ≤ max (D.miss path e -
      delivered seg (fun i => (x i : ℝ)) ys.toFinset e) 0

attribute [local irreducible] step

theorem loop_spec (v : Codec.View lab D t) (hd : Uses D allowed)
    {d n k w : ℕ} (dg : 0 < d) (dw : d ≤ 2 ^ w) (dk : Fintype.card X * 3 ≤ k)
    (ht : OnGrid d t.2) (ys : List I) (nd : ys.Nodup) (bound : t.1.length + ys.length ≤ n)
    (hn : ∀ i ∈ ys, Nested path allowed (seg i))
    (hl : ∀ i ∈ ys, label i ∈ allowed)
    (hs : ∀ i ∈ ys, seg i ⊆ path (label i)) (hx : ∀ i ∈ ys, 0 ≤ x i)
    (hg : ∀ i ∈ ys, Grid d (x i)) :
    let u := (ys.map (encode lab edges label seg x)).foldl
      (advance (Codec.rows lab path edges) (cap n k w)) t
    u.1.length ≤ t.1.length + ys.length ∧ OnGrid d u.2 ∧
      Achieved lab D path allowed label seg x ys u := by
  induction ys using List.reverseRecOn with
  | nil =>
    refine ⟨le_rfl,ht,D,⟨v⟩,hd,fun j => ?_,fun _ => le_rfl,fun e => ?_⟩
    · simp [charge]
    · simp [delivered]
  | append_singleton ys a ih =>
    have na := List.nodup_append.mp nd
    have old : ∀ i ∈ ys, i ∈ ys ++ [a] := fun _ h => List.mem_append_left _ h
    have ha : a ∈ ys ++ [a] := by simp
    have fresh : a ∉ ys.toFinset := fun h =>
      na.2.2 a (List.mem_toFinset.mp h) a List.mem_cons_self rfl
    simp only [List.length_append,List.length_singleton] at bound
    obtain ⟨ls,gr,Q,⟨vq⟩,hq,hm,ho,hq'⟩ := ih na.1 (by omega)
      (fun i hi => hn i (old i hi)) (fun i hi => hl i (old i hi))
      (fun i hi => hs i (old i hi)) (fun i hi => hx i (old i hi))
      (fun i hi => hg i (old i hi))
    obtain ⟨ls',R,⟨vr⟩,hr,hm',ho',hr'⟩ :=
      step_spec edges vq hq (hn a ha) (label a) (hl a ha) (hs a ha) (x a) (hx a ha)
    have gr' := step_grid (Codec.rows lab path edges)
      (a := encode lab edges label seg x a) gr (hg a ha)
    have growth := ls'.trans (Nat.add_le_add_right ls 1)
    rw [Nat.add_assoc] at growth
    have fits := table_bound vr gr' dg dw (growth.trans bound) dk
    simp only [List.map_append,List.map_cons,List.map_nil,List.foldl_append,List.foldl_cons,
      List.foldl_nil,advance,decide_eq_true_eq,List.length_append,
      List.length_singleton]
    rw [show encode lab edges label seg x a = ((lab.symm (label a)).val,mask edges (seg a),x a) from rfl,
      ite_eq_left fits]
    refine ⟨growth,
      gr',R,⟨vr⟩,hr,?_,fun e => (ho' e).trans (ho e),?_⟩
    · intro j
      rw [charge,List.toFinset_append,show [a].toFinset = {a} by simp,union_comm,singleton_union,
        sum_insert fresh]
      have h := hm j
      unfold charge at h
      linarith only [hm' j,h]
    · intro e
      rw [delivered,List.toFinset_append,show [a].toFinset = {a} by simp,union_comm,singleton_union,
        sum_insert fresh]
      by_cases he : e ∈ seg a
      · rw [ite_eq_left he,hr' e he,add_comm (x a : ℝ),← sub_sub]
        exact monotone_trunc (Rat.cast_nonneg.mpr (hx a ha)) (hq' e)
      · rw [ite_eq_right he,zero_add]
        exact (ho' e).trans (hq' e)

theorem batch_spec (v : Codec.View lab D t) (hd : Uses D allowed)
    (ys : List I) (nd : ys.Nodup)
    (hn : ∀ i ∈ ys, Nested path allowed (seg i))
    (hl : ∀ i ∈ ys, label i ∈ allowed)
    (hs : ∀ i ∈ ys, seg i ⊆ path (label i)) (hx : ∀ i ∈ ys, 0 ≤ x i) :
    let u := batch (Codec.rows lab path edges) (ys.map (encode lab edges label seg x)) t
    u.1.length ≤ t.1.length + ys.length ∧ Achieved lab D path allowed label seg x ys u := by
  obtain ⟨d,dg,dw,ht,hg⟩ := common_grid t (ys.map (encode lab edges label seg x))
  have h := loop_spec edges label seg x v hd dg dw (width_bound v) ht ys nd
    (n := t.1.length + (ys.map (encode lab edges label seg x)).length) (by simp)
    hn hl hs hx (fun i hi => hg _ (List.mem_map_of_mem hi))
  exact ⟨h.1,h.2.2⟩

#print axioms batch_spec
end WTAP.Frontier.Repair
end
