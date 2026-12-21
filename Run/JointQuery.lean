module

public import Run.JointCode

@[expose] public section

/-! Relate the row-major polynomial-time program to its mathematical
binary system. No dimensions are supplied separately from the arrays. -/
namespace WTAP.Frontier.JointLP
open WTAP.Time
open ScheduleData (both enumerate_both)

def rect (s n : ℕ) := (List.finRange s).product (List.finRange n)

def cols (m p e : ℕ) : List (Col m p e) :=
  both (rect m p) (both (rect m e) (both (rect m e)
    (both (rect m e) (both (List.finRange p) (List.finRange e)))))
def rows (m p e : ℕ) : List (Row m p e) :=
  both (rect m e) (both (rect m e) (both (List.finRange p) (List.finRange e)))

private theorem enumSum {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup ∧ ∀ x, x ∈ xs) (hy : ys.Nodup ∧ ∀ y, y ∈ ys) :
    (both xs ys).Nodup ∧ ∀ z, z ∈ both xs ys :=
  enumerate_both hx.1 hy.1 hx.2 hy.2

private theorem enumRect (s n : ℕ) : (rect s n).Nodup ∧ ∀ a, a ∈ rect s n :=
  ⟨(List.nodup_finRange _).product (List.nodup_finRange _),
    fun _ => List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩⟩

theorem cols_enum (m p e : ℕ) : (cols m p e).Nodup ∧ ∀ i, i ∈ cols m p e := by
  unfold cols
  repeat' first | apply enumSum | exact enumRect _ _ | exact ⟨List.nodup_finRange _, List.mem_finRange⟩

theorem rows_enum (m p e : ℕ) : (rows m p e).Nodup ∧ ∀ j, j ∈ rows m p e := by
  unfold rows
  repeat' first | apply enumSum | exact enumRect _ _ | exact ⟨List.nodup_finRange _, List.mem_finRange⟩

variable {m p e d : ℕ}

def toVar : Col m p e → Idx
  | .inl r => (0,r.1.val,r.2.val)
  | .inr (.inl r) => (1,r.1.val,r.2.val)
  | .inr (.inr (.inl r)) => (2,r.1.val,r.2.val)
  | .inr (.inr (.inr (.inl r))) => (3,r.1.val,r.2.val)
  | .inr (.inr (.inr (.inr (.inl l)))) => (4,0,l.val)
  | .inr (.inr (.inr (.inr (.inr j)))) => (5,0,j.val)

def toEq : Row m p e → Idx
  | .inl s => (0,s.1.val,s.2.val)
  | .inr (.inl s) => (1,s.1.val,s.2.val)
  | .inr (.inr (.inl l)) => (2,0,l.val)
  | .inr (.inr (.inr j)) => (3,0,j.val)

private theorem range_eq (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  rw [← List.ofFn_eq_map]
  simpa using (Codec.tabulate (n := n) (f := id) (g := Fin.val) (fun _ => rfl))

theorem vars_eq (m p e : ℕ) : varList m p e = (cols m p e).map toVar := by
  simp only [varList,rectangle,line,range_eq,cols,rect,both,List.product,List.flatMap_map,
    List.map_flatMap,List.map_append,List.map_map,Function.comp_def,toVar]

theorem eqs_eq (m p e : ℕ) : equations m p e = (rows m p e).map toEq := by
  simp only [equations,rectangle,line,range_eq,rows,rect,both,List.product,List.flatMap_map,
    List.map_flatMap,List.map_append,List.map_map,Function.comp_def,toEq]

variable (a : Fin m → ℕ) (b : Fin p → ℕ) (c : Fin e → ℕ)
    (P : Fin p → Finset (Fin e)) (M : Fin m → Finset (Fin e))

theorem term_eq (d : ℕ) (r : Row m p e) :
    term (pack d a b c P M) (toEq r) = rhs a b c r := by
  rcases r with (s|s|l|j) <;> simp [term,pack,toEq,rhs,List.sum_ofFn]

theorem coeff_eq (d : ℕ) (r : Row m p e) (u : Col m p e) :
    coeff (pack d a b c P M) (toEq r) (toVar u) = entry P M u r := by
  rcases r with (s|s|l|j) <;> rcases u with (i|i|i|i|k|k) <;>
    simp only [toEq,toVar] <;> apply Bool.eq_iff_iff.mpr <;>
    simp [entry,coeff,pack,Flow.mask,Prod.ext_iff,Fin.ext_iff]
  all_goals exact fun _ => ⟨of_decide_eq_true,decide_eq_true⟩

theorem query_eq (h : 0 < d) :
    query (pack d a b c P M) =
      Decision.encode (cols m p e) (rows m p e) (system a b c P M h) := by
  have hm : (pack d a b c P M).2.1.length = m := List.length_ofFn
  have hp : (pack d a b c P M).2.2.1.length = p := List.length_ofFn
  have he : (pack d a b c P M).2.2.2.1.length = e := List.length_ofFn
  simp only [query,hm,hp,he,vars_eq,eqs_eq,Decision.encode,List.length_map,
    List.map_map,Function.comp_def,term_eq,coeff_eq]
  rfl

private theorem chunks {α : Type} (p : ℕ) (f : α → List ℚ) (hf : ∀ i, (f i).length = p)
    (xs : List α) (tail : List ℚ) (i : ℕ) (hi : i < xs.length) :
    (((xs.flatMap f ++ tail).drop (i*p)).take p) = f xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.flatMap_cons,List.append_assoc]
    cases i with
    | zero =>
      simp only [Nat.zero_mul,List.drop_zero,List.getElem_cons_zero]
      exact hf x ▸ List.take_left
    | succ i =>
      rw [Nat.succ_mul,Nat.add_comm,← List.drop_drop,List.drop_left' (hf x),List.getElem_cons_succ]
      exact ih i (by simpa using hi)

theorem unpack_eq (q : Col m p e → ℚ) :
    unpack m p ((cols m p e).map q) =
      List.ofFn (fun i => List.ofFn (fun l => q (.inl (i,l)))) := by
  let f (i : Fin m) := List.ofFn fun l : Fin p => q (.inl (i,l))
  obtain ⟨tail,ht⟩ : ∃ tail, (cols m p e).map q = (List.finRange m).flatMap f ++ tail := by
    simp only [cols,both,rect,List.product,List.map_append,List.map_flatMap,
      Function.comp_def,f,← List.ofFn_eq_map,List.map_ofFn]
    exact ⟨_,rfl⟩
  rw [ht,unpack]
  apply Codec.tabulate
  intro i
  simpa [f] using chunks p f (fun _ => List.length_ofFn) (List.finRange m) tail i.val
    (by simp)
end WTAP.Frontier.JointLP
