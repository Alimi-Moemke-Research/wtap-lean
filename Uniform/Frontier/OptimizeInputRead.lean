module

public import Uniform.Frontier.OptimizeInput
public import Uniform.Frontier.Incidence

@[expose] public section


/-!
The parser and the path incidence algorithm work on weighted instances even
when some tree edge is uncovered. Only the tree is needed for the latter.
-/
namespace WTAP.Frontier.Optimize
open WTAP.Time Raw

def data (I : Instance) : Raw.Data :=
  (I.n,I.e,I.l,List.ofFn (fun j => label (I.T j)),
    List.ofFn (fun j => (label (I.ends j),I.c j)))

theorem parse_raw (I : Instance) (x : Tape) : Raw.parse (I.raw ++ x) = (data I,x) := by
  have he := many_read edge I.n (fun j => Input.edge (I.T j))
    (fun j => label (I.T j)) (fun j => edge_read _)
  have hl := many_read link I.n
    (fun j => Input.edge (I.ends j) ++ field (I.c j).num.natAbs ++ field (I.c j).den)
    (fun j => (label (I.ends j),I.c j))
    (fun j => link_read _ _ (I.nonneg j))
  simp only [List.append_assoc] at hl
  simp only [Raw.parse,Codec.links,Instance.raw,List.append_assoc,Codec.count_unary,
    Codec.rest_unary,data,he,hl]

theorem parse_eq (I : Instance) : Raw.parse I.raw = (data I,[]) := by
  simpa only [List.append_nil] using parse_raw I []

/-- A proof device to apply the existing tree lemmas stated for `Input`.
Using a copy of each tree edge as a link covers every edge. No original
link or cost is used here, and the algorithm never constructs this input. -/
private abbrev treeInput (I : Instance) : Input where
  n := I.n
  e := I.e
  l := I.e
  T := I.T
  ends := I.T
  r := fun _ => 1
  tree := I.tree
  cut := by
    let : DecidableEq (Fin I.e) := fun u v => Classical.propDecidable (u = v)
    refine ⟨fun _ => by simp, fun e => ?_⟩
    obtain ⟨S,ho,hc⟩ := I.tree.minimal e
    have hm : e ∈ Undirected.path I.T I.T e :=
      (Undirected.mem_path I.tree ho (Undirected.crossing I.tree ho hc) I.T e).mpr
        (Undirected.crossing I.tree ho hc)
    unfold load
    refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
      if e ∈ Undirected.path I.T I.T j then ((1 : ℚ) : ℝ) else 0)
      (fun _ _ => by split <;> simp) (Finset.mem_univ e))
    simp [hm]

theorem crosses_eq (I : Instance) (e : Fin I.e) (i : Fin I.l) :
    crosses (cutBits I.n (graph I.T) e.val) (label (I.ends i)) = decide (e ∈ I.path i) := by
  apply Bool.eq_iff_iff.mpr
  obtain ⟨ho,hn,_⟩ := below_spec (treeInput I) e
  rw [decide_eq_true_iff,Instance.path,Undirected.mem_path I.tree ho hn I.ends i]
  rw [Undirected.same,← cutBits_spec,← cutBits_spec]
  have xor (x y : Bool) : (x ^^ y) = true ↔ ¬ (x = true ↔ y = true) := by
    cases x <;> cases y <;> decide
  exact xor _ _

theorem incidence_eq (I : Instance) :
    Raw.incidence (data I) = List.ofFn fun e => List.ofFn fun i => decide (e ∈ I.path i) := by
  change (cutsTable (treeInput I).n (graph (treeInput I).T)).map (row (data I).2.2.2.2) = _
  rw [cutsTable_eq,List.map_ofFn]
  apply congrArg List.ofFn
  funext e
  simp only [Function.comp_apply,Raw.row,data,List.map_ofFn]
  exact congrArg List.ofFn (funext (crosses_eq I e))

#print axioms parse_eq
#print axioms incidence_eq
end WTAP.Frontier.Optimize
