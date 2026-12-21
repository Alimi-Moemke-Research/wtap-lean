module

public import Uniform.Frontier.CostInput

@[expose] public section

/-!
Select the first minimum in the packed support order. Rational sums
allow unrelated denominators. A scan for the minimum followed by a
filter avoids a pairwise comparison of all candidate masks.
-/
namespace WTAP.Frontier.Cost
open WTAP.Time Compress Turing.MultiTapeTM ComputableInPolyTime

def score (cs : List ℚ) (s : Tape) :=
  ((List.range cs.length).map fun i => if s.getD i false then cs.getD i 0 else 0).sum

def minimum (qs : List ℚ) := qs.foldl min (qs.getD 0 0)

def cheapest (cs : List ℚ) (ks : List Tape) :=
  let v := minimum (ks.map (score cs))
  (ks.filter fun s => decide (score cs s = v)).getD 0 []

def pick (n : ℕ) (x : Tape) :=
  let z := costs n x
  cheapest z.1 (Codec.read n z.2).1

/-- Unary link count, cost fields in link order, then the packed law. -/
def fields (x : Tape) := (Codec.count x,Codec.rest x)

def select := (fun z : ℕ × Tape => pick z.1 z.2) ∘ fields

private theorem fold_spec (qs : List ℚ) (d : ℚ) :
    let a := qs.foldl min d
    (a = d ∨ a ∈ qs) ∧ a ≤ d ∧ ∀ b ∈ qs, a ≤ b := by
  induction qs generalizing d with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨hm,hd,hs⟩ := ih (min d q)
    refine ⟨?_,hd.trans (min_le_left _ _),?_⟩
    · rw [List.foldl_cons,List.mem_cons]
      rcases hm with he|he
      · rw [he]
        rcases min_choice d q with h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr he)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact hd.trans (min_le_right _ _)
      · exact hs b hb

theorem cheapest_spec (cs : List ℚ) (ks : List Tape) (hne : 0 < ks.length) :
    cheapest cs ks ∈ ks ∧ ∀ k ∈ ks, score cs (cheapest cs ks) ≤ score cs k := by
  let qs := ks.map (score cs)
  have hq : 0 < qs.length := by simpa [qs] using hne
  obtain ⟨hm,_,hl⟩ := fold_spec qs (qs.getD 0 0)
  have hv : minimum qs ∈ qs := by
    rcases hm with h|h
    · rw [minimum,h,List.getD_eq_getElem _ _ hq]
      exact List.getElem_mem _
    · exact h
  obtain ⟨s,hs,eq⟩ := List.mem_map.mp hv
  let test (k : Tape) := decide (score cs k = minimum qs)
  have h₀ : s ∈ ks.filter test := List.mem_filter.mpr ⟨hs,decide_eq_true eq⟩
  have ha : cheapest cs ks ∈ ks.filter test := by
    change (ks.filter test).getD 0 [] ∈ ks.filter test
    rw [List.getD_eq_getElem _ _ (List.length_pos_of_mem h₀)]
    exact List.getElem_mem _
  obtain ⟨hak,hav⟩ := List.mem_filter.mp ha
  have hval : score cs (cheapest cs ks) = minimum qs := of_decide_eq_true hav
  refine ⟨hak,fun k hk => ?_⟩
  rw [hval]
  exact hl _ (List.mem_map.mpr ⟨k,hk,rfl⟩)

theorem score_time : ComputableInPolyTime (fun z : List ℚ × Tape => score z.1 z.2)
    (encProd wEnc keyEnc) encRat := by
  have n := (length_list encRat).comp (fst wEnc keyEnc)
  have p := fst (encProd wEnc keyEnc) encUnary
  have i := snd (encProd wEnc keyEnc) encUnary
  have h := listGetDWithInput p.snd' i false
  have q := listGetDWithInput p.fst' i 0
  exact rat_sum.comp (listTabulate (g := fun (z : List ℚ × Tape) j =>
    if z.2.getD j false then z.1.getD j 0 else 0) n (h.ite q (const 0)))

theorem cheapest_time : ComputableInPolyTime (fun z : List ℚ × List Tape => cheapest z.1 z.2)
    (encProd wEnc keysEnc) keyEnc := by
  have cs := fst wEnc keysEnc
  have ks := snd wEnc keysEnc
  have qs := mapWith (f := fun z : List ℚ × Tape => score z.1 z.2) score_time cs ks
  have m := rat_listMinD.comp ((listGetDWithInput qs (const 0) 0).prod qs)
  have p := fst (encProd wEnc keysEnc) keyEnc
  have q := score_time.comp (p.fst'.prod (snd _ _))
  have ys := filterWithInput (test := fun (z : List ℚ × List Tape) k =>
    decide (score z.1 k = minimum (z.2.map (score z.1)))) ks (q.decide_eq' (m.comp p))
  exact listGetDWithInput ys (const 0) []

theorem pick_time : ComputableInPolyTime (fun z : ℕ × Tape => pick z.1 z.2)
    (encProd encUnary encBits) encBits := by
  have a := Codec.read_time.comp ((fst encUnary encBits).prod costs_time.snd')
  have b := cheapest_time.comp (costs_time.fst'.prod a.fst')
  exact (bits_encList_polyTime encBool).2.comp b

theorem fields_time : ComputableInPolyTime fields encBits (encProd encUnary encBits) := by
  have x := (bits_encList_polyTime encBool).1
  have s := (bits_encList_polyTime encBool).2.comp (Codec.rest_time.comp x)
  exact (Codec.count_time.comp x).prod s

theorem select_time : ComputableInPolyTime select encBits encBits :=
  pick_time.comp fields_time

#print axioms select_time
#print axioms cheapest_spec
end WTAP.Frontier.Cost
