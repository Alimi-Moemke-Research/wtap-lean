module

public import Uniform.Frontier.RepairBatch
public import Uniform.Frontier.RepairSpec

@[expose] public section

/-!
For a valid table the arithmetic grid and atom count give a bound for
every intermediate encoding. The size check in the list machine never
rejects an actual repair.
-/
namespace WTAP.Frontier.Repair
open WTAP.Time Compress Turing.MultiTapeTM

theorem key_bits (k : Tape) : (keyEnc k).length = k.length * 3 := by
  induction k with
  | nil => simp [keyEnc]
  | cons a xs ih =>
    simp only [keyEnc,length_encList,List.map_cons,List.sum_cons,encBool_apply,List.length_cons,
      List.length_nil] at ih ⊢
    omega

variable {X E : Type} [Fintype X] {lab : Fin (Fintype.card X) ≃ X}
    {D : Law X} {t : Table} (v : Codec.View lab D t)

include v in
theorem width_bound : Fintype.card X * 3 ≤ (keysEnc t.1).length := by
  have hn : t.1.length ≠ 0 := by
    intro h
    have hw := List.length_eq_zero_iff.mp (v.valid.dim.trans h)
    have hsum := v.total
    rw [hw,List.sum_nil] at hsum
    exact zero_ne_one hsum
  obtain ⟨k,hk⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hn)
  have he := SizedListEncoding.length_elem_le (encA := keyEnc) (encL := keysEnc) _ _ hk
  rwa [key_bits,v.width k hk] at he

include v in
theorem table_bound {d n k w : ℕ} (ht : OnGrid d t.2)
    (hd : 0 < d) (hw : d ≤ 2 ^ w) (hn : t.1.length ≤ n)
    (hk : Fintype.card X * 3 ≤ k) : (tableEnc t).length ≤ cap n k w := by
  have keys : (keysEnc t.1).length ≤ n * (2*k+1) := by
    refine (length_encList_le keyEnc t.1 (b := k) ?_).trans (Nat.mul_le_mul_right _ hn)
    intro a ha
    rwa [key_bits,v.width a ha]
  have weights := bits_bound v.valid.prob hd hw ht
  rw [v.valid.dim] at weights
  rw [tableEnc,length_encProd]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ keys) _)
    (weights.trans (Nat.mul_le_mul_right _ hn))

theorem common_grid (t : Table) (es : List Event) :
    ∃ d, 0 < d ∧ d ≤ 2 ^ bits (weights t es) ∧ OnGrid d t.2 ∧
      ∀ a ∈ es, Grid d a.2.2 := by
  obtain ⟨hd,hb,hg⟩ := scale_spec (weights t es)
  exact ⟨_,hd,hb,fun q hq => hg q (List.mem_append_left _ hq),
    fun a ha => hg _ (List.mem_append_right _ (List.mem_map_of_mem ha))⟩

#print axioms table_bound
end WTAP.Frontier.Repair
