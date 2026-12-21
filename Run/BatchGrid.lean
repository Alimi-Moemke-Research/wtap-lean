module

public import Run.BatchSpec

@[expose] public section

/-!
The bit increment from local rounding is additive. Clearing the entire
joint LP costs at most its width bound once. Each local solver contributes
a multiplier independent of the inherited parent numerator.
-/
namespace WTAP.Frontier.ExactBatch
open WTAP.Time Trimming Purchase

theorem grid_bound {m p : ℕ} (j : Sharing.Job) (q : Fin m → Fin p → ℚ)
    (hn : ∀ i l, 0 ≤ (q i l : ℝ))
    {k : ℕ} (hk : 0 < k) (hg : ∀ i l, (q i l).den ∣ j.2.2.1*k) :
    grid (j,List.ofFn fun i => List.ofFn (q i)) ≤ k := by
  apply Nat.le_of_dvd hk
  apply Codec.common_min hk
  intro r hr
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
  obtain ⟨row,hrow,hy⟩ := List.mem_flatten.mp hy
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hrow
  obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hy
  refine ⟨↑(Codec.numerator (j.2.2.1*k) (q i l)),?_⟩
  have pos : 0 ≤ q i l := by exact_mod_cast hn i l
  rw [Int.cast_natCast,← Codec.numerator_eq pos (hg i l),Nat.cast_mul]
  exact mul_left_comm _ _ _ |>.trans (mul_assoc _ _ _).symm

theorem grid_num {m p : ℕ} (j : Sharing.Job) (q : Fin m → Fin p → ℚ)
    (hn : ∀ i l, 0 ≤ (q i l : ℝ)) (i : Fin m) (l : Fin p) :
    let k := grid (j,List.ofFn fun i => List.ofFn (q i))
    (Codec.numerator (j.2.2.1*k) (q i l) : ℝ) = j.2.2.1 * (k:ℝ) * (q i l:ℝ) := by
  intro k
  let d := j.2.2.1
  have hdiv : ((d:ℚ) * q i l).den ∣ k := by
    refine (Codec.common_dvd _ k).mp (dvd_refl _) _ (List.mem_map.mpr ⟨q i l,?_,rfl⟩)
    exact List.mem_flatten.mpr ⟨List.ofFn (q i),List.mem_ofFn.mpr ⟨i,rfl⟩,
      List.mem_ofFn.mpr ⟨l,rfl⟩⟩
  have pos : 0 ≤ q i l := by exact_mod_cast hn i l
  have eq := Codec.numerator_eq (mul_nonneg (Nat.cast_nonneg d) pos) hdiv
  have eq' : (d*k : ℕ) * (q i l:ℚ) = (k:ℚ) * ((d:ℚ) * q i l) := by
    rw [Nat.cast_mul,mul_assoc,mul_left_comm]
  have hnum : Codec.numerator (d*k) (q i l) = Codec.numerator k ((d:ℚ) * q i l) := by
    simp only [Codec.numerator,eq']
  have eq'' := congrArg (fun r : ℚ => (r:ℝ)) (eq'.trans eq)
  rw [show j.2.2.1 = d from rfl,hnum]
  simpa only [Rat.cast_mul,Rat.cast_natCast,Nat.cast_mul] using eq''.symm

theorem cancelled {d a k t r : ℕ} (hd : 0 < d) (ha : 0 < a) (hk : 0 < k)
    (ht : 0 < t) (h : t ∣ r) (z : ℤ) :
    Repair.Grid (d*(k*r)) (fraction d a (a*k*t) z) := by
  obtain ⟨s,rfl⟩ := h
  refine ⟨z * s,?_⟩
  simp only [fraction,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  field_simp

def Small (s : Solver) (z : Args) (w i : ℕ) : Prop :=
  (s (query z i)).2.length ≤ w ∧ 0 < (tag z i).2.1 ∧
  ∃ t : ℕ, 0 < t ∧ t ≤ 2^(w*w) ∧ (s (query z i)).1 = (tag z i).2.1 * grid z * t

private theorem product_bound {s : Solver} {z : Args} {w : ℕ}
    (is : List ℕ) (h : ∀ i ∈ is, Small s z w i) :
    (is.flatMap (item s z)).length ≤ is.length * w ∧
    ∃ r : ℕ, 0 < r ∧ r ≤ 2 ^ (is.length * (w*w)) ∧ ∀ i ∈ is,
      ∃ t : ℕ, 0 < t ∧ t ∣ r ∧ (s (query z i)).1 = (tag z i).2.1 * grid z * t := by
  induction is with
  | nil => exact ⟨by simp,1,by decide,by simp,by simp⟩
  | cons i is ih =>
    obtain ⟨hl,_,t,hp,hw,he⟩ := h i List.mem_cons_self
    obtain ⟨len,k,hk,hb,hm⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    refine ⟨?_,k*t,Nat.mul_pos hk hp,?_,?_⟩
    · rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      unfold item block
      rw [List.length_map]
      exact Nat.add_le_add len hl
    · rw [List.length_cons,Nat.succ_mul,pow_add]
      exact Nat.mul_le_mul hb hw
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨t,hp,dvd_mul_left _ _,he⟩
      · obtain ⟨t',hp',hd,he'⟩ := hm a ha
        exact ⟨t',hp',hd.trans (dvd_mul_right _ _),he'⟩

theorem shared_bound {s : Solver} {z : Args} (a : Allocation.Prepared)
    (hd : 0 < z.1.2.2.1) (hm : z.2.length ≤ width z.1.1)
    (hg : grid z ≤ 2^(JointLP.bits (width z.1.1) (width z.1.1) (width z.1.1)))
    (h : ∀ i < z.2.length, Small s z (width z.1.1) i) :
    Trace.SharedBound (n z.1.1 a) (b z.1.1 a) z.1.2.2.1 (run s z) := by
  have hw := (List.length_range (n := z.2.length)).le.trans hm
  obtain ⟨len,k,hk,hb,hmul⟩ := product_bound (List.range z.2.length)
    (fun i hi => h i (List.mem_range.mp hi))
  refine ⟨(collect_length _).trans (len.trans (Nat.mul_le_mul_right _ hw)),
    grid z*k,Nat.mul_pos (Codec.common_pos _) hk,?_,collect_grid ?_⟩
  · rw [b,pow_add]
    exact Nat.mul_le_mul hg (hb.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ hw)))
  · intro r hr
    obtain ⟨i,hi,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨t,ht,htk,he⟩ := hmul i hi
    dsimp only
    rw [he]
    exact cancelled hd (h i (List.mem_range.mp hi)).2.1 (Codec.common_pos _) ht htk _

#print axioms shared_bound
end WTAP.Frontier.ExactBatch
