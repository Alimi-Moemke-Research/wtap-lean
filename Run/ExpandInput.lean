module

public import Run.ExpandTree
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Extending a feasible Cut LP input by one unit link per chain edge. -/
noncomputable section
namespace WTAP.Frontier.Expand
open Time Price Finset Undirected
open scoped Classical

variable (I : Input)

abbrev count := Fintype.card (Fin I.n)
abbrev extra := count I * I.e
abbrev vcount := count I * (I.e+1)

def old (i : Fin I.l) (b : Bool) : Fin (vcount I) :=
  rootAt I.e (Raw.tips I i b)

def link : Fin (I.l + extra I) → Bool → Fin (vcount I) :=
  splice (old I) (fun p => edge (Raw.tree I) (Fin.natAdd I.e p))

def frac : Fin (I.l + extra I) → ℚ := splice I.r (fun _ => 1)

theorem graphTree : IsTree (edge (Raw.tree I)) := istree _ (Raw.common_root I)

def back (w : Fin (vcount I)) : Fin I.n :=
  (Raw.perm I).symm (finProdFinEquiv.symm w).1

@[simp] theorem back_old (v : Fin I.n) (i : Fin (I.e+1)) :
    back I (node (Raw.perm I v) i) = v := by
  simp only [back,node,Equiv.symm_apply_apply]

theorem old_step (S : Fin I.n → Prop) (i : Fin I.e) :
    same (S ∘ back I) (edge (Raw.tree I) (Fin.castAdd (extra I) i)) ↔ same S (I.T i) := by
  rw [oriented S _ (Raw.parentBit I i)]
  simp only [same,edge,Bool.false_eq_true,ite_false,ite_true,comb,splice_left,attach,
    Function.comp_apply,Raw.tree,rootAt,back_old]

theorem chain_step (S : Fin I.n → Prop) (p : Fin (extra I)) :
    same (S ∘ back I) (edge (Raw.tree I) (Fin.natAdd I.e p)) := by
  simp only [same,edge,Bool.false_eq_true,ite_false,ite_true,comb,splice_right,
    Function.comp_apply,back,first,last,node,Equiv.symm_apply_apply]

abbrev routes := path (edge (Raw.tree I)) (link I)

theorem incidence (i : Fin I.e) (j : Fin (I.l+extra I)) :
    Fin.castAdd (extra I) i ∈ routes I j ↔ ¬ same (Raw.below I i ∘ back I) (link I j) := by
  obtain ⟨ho,hn,_⟩ := Raw.below_spec I i
  apply mem_path (graphTree I) _ (mt (old_step I _ i).mp hn)
  intro k hk
  cases k using Fin.addCases with
  | left k => exact (old_step I _ k).mpr (ho k (fun h => hk (congrArg (Fin.castAdd _) h)))
  | right k => exact chain_step I _ k

theorem old_path (i : Fin I.e) (j : Fin I.l) :
    Fin.castAdd (extra I) i ∈ routes I (Fin.castAdd (extra I) j) ↔ i ∈ path I.T I.ends j := by
  obtain ⟨ho,hn,_⟩ := Raw.below_spec I i
  rw [incidence,mem_path I.tree ho hn,link,splice_left]
  simp only [same,Function.comp_apply,old,rootAt,Raw.tips,back_old]

theorem aux_path (i : Fin I.e) (p : Fin (extra I)) :
    Fin.castAdd (extra I) i ∉ routes I (Fin.natAdd I.l p) := by
  rw [incidence,link,splice_right]
  exact not_not.mpr (chain_step I _ p)

theorem self_path (p : Fin (extra I)) : Fin.natAdd I.e p ∈ routes I (Fin.natAdd I.l p) := by
  obtain ⟨S,ho,hc⟩ := (graphTree I).minimal (Fin.natAdd I.e p)
  apply (mem_path (graphTree I) ho (crossing (graphTree I) ho hc) _ _).mpr
  rw [link,splice_right]
  exact crossing (graphTree I) ho hc

theorem feasible : Cut (routes I) (fun i => (frac I i : ℝ)) := by
  have hn (i : Fin (I.l + extra I)) : 0 ≤ (frac I i : ℝ) := by
    cases i using Fin.addCases with
    | left i => simpa only [frac,splice_left] using (I.cut.1 i)
    | right i => simp [frac]
  refine ⟨hn, ?_⟩
  intro i
  cases i using Fin.addCases with
  | left i =>
    rw [load,Fin.sum_univ_add]
    simp only [frac,splice_left,old_path,aux_path,ite_false,sum_const_zero,add_zero]
    refine le_trans (I.cut.2 i) ?_
    unfold load
    apply sum_le_sum
    intro j _
    by_cases h : i ∈ path I.T I.ends j <;> simp only [h,ite_true,ite_false,le_refl]
  | right p =>
    unfold load
    refine le_trans ?_ (single_le_sum ?_ (mem_univ (Fin.natAdd I.l p)))
    · simp [frac,self_path]
    · intro j _
      split <;> first | exact hn j | exact le_rfl

def expand : Input where
  n := vcount I
  e := I.e+extra I
  l := I.l+extra I
  T := edge (Raw.tree I)
  ends := link I
  r := frac I
  tree := graphTree I
  cut := feasible I

/-- Rerooting the expanded graph from raw input preserves its directions. -/
theorem parent (i : Fin (expand I).e) : Raw.parentBit (expand I) i = false := by
  let J := expand I
  let D := comb (Raw.tree I)
  let r := rootAt I.e (Raw.perm I (Raw.root I))
  have er : r = Raw.root J := by
    apply Fin.ext
    change (node (Raw.perm I (Raw.root I)) (0 : Fin (I.e+1))).val = 0
    simp [node,Raw.root_zero]
  have no (v : Fin J.n) (h : Below D r v) (hv : v < D.dst i) : ¬ Raw.below J i v := by
    induction h with
    | self =>
      rw [er]
      exact (Raw.below_spec J i).2.2
    | down j _ ih =>
      have ne : j ≠ i := fun e => hv.ne (congrArg D.dst e)
      have eq : Raw.below J i (D.src j) ↔ Raw.below J i (D.dst j) :=
        (Raw.below_spec J i).1 j ne
      exact fun he => ih ((D.down j).trans hv) (eq.mpr he)
  have noSrc := no (D.src i) (connected _ (Raw.common_root I) _) (D.down i)
  apply Bool.eq_false_iff.mpr
  intro he
  apply noSrc
  exact (Raw.cutBits_spec J i (J.T i false)).mp he

def Binary (J : Input) : Prop :=
  ∀ v, (univ.filter fun i => (Raw.tree J).src i = v).card ≤ 2

theorem binary_expanded : Binary (expand I) := by
  intro v
  obtain ⟨u,rfl⟩ := (Raw.perm (expand I)).surjective v
  have hs : ∀ i, (Raw.tree (expand I)).src i =
      Raw.perm (expand I) ((comb (Raw.tree I)).src i) := by
    intro i
    change Raw.perm (expand I) ((expand I).T i (Raw.parentBit (expand I) i)) = _
    rw [parent]
    rfl
  refine le_trans (card_le_card ?_) (binary (Raw.tree I) u)
  intro i hi
  have he := (mem_filter.mp hi).2
  rw [hs] at he
  have valid (v : Fin (count I*(I.e+1))) (j : Fin (I.e+count I*I.e))
      (h : (comb (Raw.tree I)).src j = v) :
      j ∈ (univ.filter fun k => (comb (Raw.tree I)).src k = v) :=
    mem_filter.mpr ⟨mem_univ _,h⟩
  exact valid u i ((Raw.perm (expand I)).injective he)

#print axioms feasible
#print axioms binary_expanded
end WTAP.Frontier.Expand
end
