module

public import Uniform.Frontier.PurchaseRun
public import Uniform.Frontier.PurchaseBill
public import Uniform.Frontier.TraceVisit

@[expose] public section

/-!
For the whole shared purchase multiply the local denominators once
per cell. Every contribution then lies on the resulting grid times
the incoming grid. Merging coincident masks preserves this grid and
can only reduce the size of the table.
-/
namespace WTAP.Frontier.Purchase

theorem fraction_grid {d k m : ℕ} (hd : 0 < d) (hm : 0 < m) (hk : m ∣ k)
    (a : ℕ) (r : ℤ) : Repair.Grid (d*k) (fraction d a m r) := by
  obtain ⟨q,rfl⟩ := hk
  refine ⟨a * r * q,?_⟩
  rw [fraction,← Nat.mul_assoc,Nat.cast_mul,Nat.cast_mul,mul_right_comm,
    mul_mul_mul_comm,mul_div_cancel₀ _ (Nat.cast_pos.mpr hd).ne',
    mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne',Int.cast_mul,Int.cast_mul,
    Int.cast_natCast,Int.cast_natCast]

variable {s : Solver} {z : Sharing.Job}

private theorem batch_bound (cs : List Marks.Tagged)
    (h : ∀ c ∈ cs, (answer s z c).2.length ≤ width z.1 ∧
      0 < (answer s z c).1 ∧ (answer s z c).1 ≤ 2 ^ bits z.1) :
    (batch s z cs).length ≤ cs.length * width z.1 ∧
    ∃ k : ℕ, 0 < k ∧ k ≤ 2 ^ (cs.length * bits z.1) ∧ ∀ c ∈ cs, (answer s z c).1 ∣ k := by
  induction cs with
  | nil => exact ⟨by simp [batch],1,by decide,by simp,by simp⟩
  | cons c cs ih =>
    obtain ⟨hl,hp,hw⟩ := h c List.mem_cons_self
    obtain ⟨len,k,hk,hb,hm⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    refine ⟨?_,k * (answer s z c).1,Nat.mul_pos hk hp,?_,?_⟩
    · change (block z c (answer s z c) ++ batch s z cs).length ≤ _
      rw [List.length_append,block,List.length_map,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add len hl
    · rw [List.length_cons,Nat.succ_mul,pow_add]
      exact Nat.mul_le_mul hb hw
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact dvd_mul_left _ _
      · exact (hm a ha).trans (dvd_mul_right _ _)

theorem bound {a : Allocation.Prepared} (hd : 0 < z.2.2.1)
    (hl : (Sharing.tickets z).length ≤ cells z.1)
    (h : ∀ c ∈ Sharing.tickets z, (answer s z c).2.length ≤ width z.1 ∧
      0 < (answer s z c).1 ∧ (answer s z c).1 ≤ 2 ^ bits z.1) :
    Trace.SharedBound (n z.1 a) (b z.1 a) z.2.2.1 (run s z) := by
  obtain ⟨len,k,hk,hb,hm⟩ := batch_bound (Sharing.tickets z) h
  refine ⟨(collect_length _).trans (len.trans (Nat.mul_le_mul_right _ hl)),k,hk,
    hb.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hl)),collect_grid ?_⟩
  intro r hr
  obtain ⟨c,hc,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hr
  exact fraction_grid hd (h c hc).2.1 (hm c hc) _ _

#print axioms bound
end WTAP.Frontier.Purchase
