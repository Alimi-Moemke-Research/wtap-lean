module

public import Uniform.Frontier.MarksTime
public import Uniform.Frontier.MarksExact
public import Uniform.Frontier.MarksSparse
public import Uniform.Frontier.Rank

@[expose] public section

/-!
Run the refinement for each old atom. The input is one placement table
per fresh piece, in piece, atom, mark order. The output retains the old
atom order so that subsequent operations can read off the parent state.
-/
namespace WTAP.Frontier.Marks
open Turing.MultiTapeTM ComputableInPolyTime Finset

abbrev Batch := List ℕ × List (List (List ℕ))
abbrev batchEnc := encProd rowEnc (encList (encList rowEnc))

def packet (w : Batch) (i : ℕ) : Input :=
  (w.1.getD i 0,w.2.map fun t => t.getD i [])

def batch (w : Batch) := (List.range w.1.length).map fun i => run (packet w i)

theorem packet_time : ComputableInPolyTime (fun z : Batch × ℕ => packet z.1 z.2)
    (encProd batchEnc encUnary) inputEnc := by
  have w := fst batchEnc encUnary
  have i := snd batchEnc encUnary
  have h := listGetDWithInput (snd encUnary (encList rowEnc)) (fst _ _) []
  exact (listGetDWithInput w.fst' i 0).prod
    (mapWith (f := fun z : ℕ × List (List ℕ) => z.2.getD z.1 []) h i w.snd')

theorem batch_time : ComputableInPolyTime batch batchEnc (encList (encList cellEnc)) :=
  listTabulate (g := fun w i => run (packet w i))
    ((length_list encNat).comp (id' (encIn := batchEnc)).fst') (run_time.comp packet_time)

variable {n p m : ℕ} (x : Fin n → ℕ) (Q : Fin p → Fin n → Fin m → ℕ)

def encode : Batch :=
  (List.ofFn x,List.ofFn fun l => List.ofFn fun i => List.ofFn (Q l i))

def atom (i : Fin n) : Input := (x i,List.ofFn fun l => List.ofFn (Q l i))

theorem packet_spec (i : Fin n) : packet (encode x Q) i.val = atom x Q i := by
  simp only [packet,encode,atom,List.map_ofFn,Function.comp_def,Raw.tab_get]

theorem batch_spec : batch (encode x Q) = List.ofFn fun i => run (atom x Q i) := by
  have hn : (encode x Q).1.length = n := List.length_ofFn
  rw [batch,hn]
  exact Codec.tabulate (fun i => congrArg run (packet_spec x Q i))

variable (hq : ∀ l i, ∑ j, Q l i j = x i)
include hq

theorem balanced (i : Fin n) : Balanced (atom x Q i) := by
  intro r hr
  obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hr
  rw [List.sum_ofFn,hq]; rfl

theorem atom_total (i : Fin n) : ((run (atom x Q i)).map Prod.fst).sum = x i :=
  total (balanced x Q hq i)

theorem atom_valid (i : Fin n) {c : Cell} (hc : c ∈ run (atom x Q i)) (l : Fin p) :
    c.2.getD l.val 0 < m := by
  have h := valid (balanced x Q hq i) hc l.val (by simp [atom])
  simpa only [atom,Raw.tab_get,List.length_ofFn] using h

theorem atom_marginal (i : Fin n) (l : Fin p) (j : Fin m) :
    ((run (atom x Q i)).map fun c => if c.2.getD l.val 0 = j.val then c.1 else 0).sum =
      Q l i j := by
  rw [marginal (balanced x Q hq i) _ (by simp [atom])]
  simp only [atom,Raw.tab_get]

/-- If each piece adds at most k positive entries to the old support,
all p pieces together create at most p*k additional cells. -/
theorem batch_count {k : ℕ}
    (hs : ∀ l, ∑ i, (univ.filter fun j => 0 < Q l i j).card ≤
      (univ.filter fun i => 0 < x i).card + k) :
    ((batch (encode x Q)).map List.length).sum ≤
      (univ.filter fun i => 0 < x i).card + p*k := by
  let base (i : Fin n) := if 0 < x i then 1 else 0
  let extra (i : Fin n) (l : Fin p) := support (List.ofFn (Q l i)) - 1
  have hb : ∑ i, base i = (univ.filter fun i => 0 < x i).card := by
    unfold base
    rw [← sum_filter]
    simp
  have he (l : Fin p) : ∑ i, extra i l ≤ k := by
    have hh : ∑ i, (base i + extra i l) ≤ ∑ i, (univ.filter fun j => 0 < Q l i j).card := by
      apply sum_le_sum
      intro i _
      rw [← support_ofFn]
      unfold base extra
      split
      · next h =>
        have hp : 0 < support (List.ofFn (Q l i)) :=
          support_pos (by rw [List.sum_ofFn,hq]; exact h)
        omega
      · omega
    rw [sum_add_distrib,hb] at hh
    exact Nat.le_of_add_le_add_left (hh.trans (hs l))
  rw [batch_spec,List.map_ofFn,List.sum_ofFn]
  calc
    _ ≤ ∑ i, (base i + ∑ l, extra i l) := by
      apply sum_le_sum
      intro i _
      have h := sparse (balanced x Q hq i)
      simp only [atom,List.map_ofFn,List.sum_ofFn,Function.comp_def] at h
      exact h
    _ = (univ.filter fun i => 0 < x i).card + ∑ l, ∑ i, extra i l := by
      rw [sum_add_distrib,hb,sum_comm]
    _ ≤ _ := Nat.add_le_add_left (by simpa using sum_le_sum (s := univ) (fun l _ => he l)) _

#print axioms batch_time
#print axioms atom_total
#print axioms atom_marginal
#print axioms batch_count
end WTAP.Frontier.Marks
