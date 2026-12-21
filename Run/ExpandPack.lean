module

public import Run.ExpandProgram

@[expose] public section

/-! Identification of the converted bit string with an ordinary
binary tree instance followed by its nonnegative cost vector. -/
noncomputable section
namespace WTAP.Frontier.Expand
open Time Time.Selection.Rational

variable (I : Input) (c : Fin I.l → ℚ)

def price : Fin (I.l+extra I) → ℚ := splice c (fun _ => 0)

theorem nonneg (hc : ∀ i, 0 ≤ c i) : ∀ i, 0 ≤ price I c i := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa only [price,splice_left] using hc i
  | right _ => simp [price]

def instanceOf (hc : ∀ i, 0 ≤ c i) : Optimize.Instance where
  n := (expand I).n
  e := (expand I).e
  l := (expand I).l
  T := (expand I).T
  ends := (expand I).ends
  c := price I c
  tree := (expand I).tree
  nonneg := nonneg I c hc

private theorem split {a b : ℕ} {α : Type} (f : Fin (a+b) → α) :
    List.ofFn f = List.ofFn (fun i => f (Fin.castAdd b i)) ++
      List.ofFn (fun i => f (Fin.natAdd a i)) := List.ofFn_add

private theorem pair {α β : Type} {n : ℕ} (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn fun i => (f i,g i) := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_zip,List.getElem_ofFn,List.getElem_ofFn,List.getElem_ofFn]

theorem chain_record (p : Fin (extra I)) :
    chain I.e p.val = Raw.label (edge (Raw.tree I) (Fin.natAdd I.e p)) := by
  simp only [Raw.label,edge,Bool.false_eq_true,ite_false,ite_true,comb,splice_right,
    first,last,node,finProdFinEquiv_apply_val,Fin.val_succ,Fin.val_castSucc]
  change ((p.val % I.e) + (I.e+1)*(p.val/I.e), (p.val % I.e) + (I.e+1)*(p.val/I.e)+1) =
    (p.val % I.e + (I.e+1)*(p.val/I.e),p.val % I.e+1 + (I.e+1)*(p.val/I.e))
  exact Prod.ext rfl (by dsimp; omega)

theorem chains : chainList (count I) I.e = List.ofFn
    (fun p : Fin (extra I) => Raw.label (edge (Raw.tree I) (Fin.natAdd I.e p))) :=
  Codec.tabulate (chain_record I)

theorem edges : edgeList I.e (Raw.directed I) = List.ofFn
    (fun i : Fin I.e => Raw.label (edge (Raw.tree I) (Fin.castAdd (extra I) i))) := by
  apply Codec.tabulate
  intro i
  simp only [Raw.directed,Raw.tab_get,place,Raw.label,edge,Bool.false_eq_true,ite_false,
    ite_true,comb,splice_left,attach,Function.comp_apply,rootAt,node,finProdFinEquiv_apply_val,
    Fin.val_succ,Fin.val_zero,Nat.zero_add]

theorem tips : (Raw.endpoints I).map (keep I.e) = List.ofFn
    (fun i => Raw.label (old I i)) := by
  simp only [Raw.endpoints,List.map_ofFn,Function.comp_def,Raw.label,keep,old,rootAt,node,
    finProdFinEquiv_apply_val,Fin.val_zero,Nat.zero_add]

theorem tables_spec (hc : ∀ i, 0 ≤ c i) :
    tables (count I) I.e I.l (Raw.directed I) (Raw.endpoints I)
      (List.ofFn I.r) (List.ofFn c) =
    (Optimize.data (instanceOf I c hc),List.ofFn (expand I).r) := by
  change _ = ((vcount I,I.e+extra I,I.l+extra I,
    List.ofFn (fun j => Raw.label (edge (Raw.tree I) j)),
    List.ofFn (fun j => (Raw.label (link I j),price I c j))),List.ofFn (frac I))
  simp only [tables,chains,edges,tips,pair,List.map_ofFn]
  rw [split (fun j => Raw.label (edge (Raw.tree I) j)),
      split (fun j => (Raw.label (link I j),price I c j)),split (frac I)]
  simp only [frac,price,link,splice_left,splice_right,Function.comp_def,List.ofFn_const]

theorem convert_spec (hc : ∀ i, 0 ≤ c i) :
    convert (I.raw ++ encode c) = (expand I).raw ++ encode (price I c) := by
  have hh : Cost.costs I.l (encode c) = (List.ofFn c,[]) := by
    simpa only [List.append_nil] using Cost.costs_read c hc []
  simp only [convert,Raw.parse_raw,Raw.layout_spec]
  change Optimize.pack (tables I.n I.e I.l (Raw.directed I) (Raw.endpoints I)
    (List.ofFn I.r) (Cost.costs I.l (encode c)).1) = _
  rw [hh,show I.n = count I from (Fintype.card_fin _).symm,tables_spec I c hc]
  exact Optimize.pack_spec (instanceOf I c hc) (expand I).r (expand I).cut

#print axioms convert_spec
#print axioms convert_time
end WTAP.Frontier.Expand
end
