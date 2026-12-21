module

public import Uniform.Frontier.RealDecompFace

@[expose] public section

/-! The two nested loops with the feasibility routine eliminated. No LP
query is used. Each outer pass locates an integral cover in the current
face by the walk of DecompFace, then extracts as much weight as possible
on that cover. Only the outer multiplier affects the output grid. -/
namespace WTAP.Time.Decomp
open Finset Local Local.Separation WTAP.Frontier.Active
variable {K : KernelBound}

variable {L E : Type} [Fintype L] [Fintype E] [DecidableEq E] [DecidableEq L]
  {P : L → Finset E} {s : Sep L E} {x : Data L} {k f : ℕ}

/-- The outer ray routine never looks at the feasibility field. -/
def sepTest (s : Sep L E) : Oracles L E := ⟨fun _ _ => false,s⟩

def one (K : KernelBound) (lab : Fin (Fintype.card L) ≃ L) (P : L → Finset E) (s : Sep L E) (f : ℕ) (x : Data L) : Extract L × ℕ :=
  let v := choose K lab P s f x
  let c := bisect (test (sepTest s) x v.1) f 0 (high x E)
  let r := (s (probe v.1 x E (c.1+1))).getD (total L E)
  (⟨v.1,evalZ P x r,evalZ P (atom v.1) r,0,c.2+1⟩,v.2)

omit [DecidableEq L] in
theorem IsSep.extend (hs : IsSep P s) :
    ∃ O : Oracles L E, O.sep = s ∧ Correct P O := by
  classical
  refine ⟨⟨fun x q => decide (Query P x q),s⟩,rfl,
    fun _ _ => by simp,hs.accept,fun x r hr => ?_⟩
  rw [← cast_eval]
  exact_mod_cast hs.reject x r hr

theorem one_spec (K : KernelBound) (lab : Fin (Fintype.card L) ≃ L) (hi : OddIntegral P) (hs : IsSep P s) (he : Fintype.card E ≤ Fintype.card L)
    (hx : Cone P (real x)) (h : 0 < x none) (hf : high x E ≤ 2^f) :
    let a := one K lab P s f x
    Good P x a.1 ∧ a.1.asks = 0 ∧ a.1.tests = f+1 ∧ a.2 ≤ Fintype.card L * (inner K L E f + 3) := by
  have hb : (x none).toNat ≤ 2^f :=
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos mulCap_pos)).trans (le_of_lt (Nat.lt_of_succ_le hf))
  obtain ⟨hc,hcov,hcnt⟩ := choose_spec K lab hi hs he hx h hb
  obtain ⟨⟨a,t⟩,rfl,ho⟩ := hs.extend
  have hp : 0 < high x E := Nat.succ_pos _
  obtain ⟨_,_,hlo,hhi,hf'⟩ := bisect_spec _ f 0 (high x E) (test_zero ho hx _)
    (test_high ho hx (choose K lab P t f x).1) hp (by simpa using hf)
  obtain ⟨hl',hh⟩ := test_pair ho _ _ _ hlo hhi
  exact ⟨exact_step hx hc hcov hl' hh _ _,rfl,congrArg (· + 1) hf',hcnt⟩

/-- The extra count records all separator calls inside vertex searches.
The test counter in Result records the outer ray calls only. -/
def direct (K : KernelBound) (lab : Fin (Fintype.card L) ≃ L) (P : L → Finset E) (s : Sep L E) (f : ℕ) :
    ℕ → Data L → Result L × ℕ
  | 0, _ => (result0 L,0)
  | k+1, x =>
    if 0 < x none then
      let e := one K lab P s f x
      let t := direct K lab P s f k (e.1.rest x)
      (t.1.cons e.1,e.2 + t.2)
    else (result0 L,0)

theorem direct_spec (K : KernelBound) (lab : Fin (Fintype.card L) ≃ L) (hi : OddIntegral P) (hs : IsSep P s) (he : Fintype.card E ≤ Fintype.card L)
    (hx : Cone P (real x)) (hk : rank P x ≤ k)
    (hf : (mulCap L E)^(k+2) * (x none).toNat + 1 ≤ 2^f) :
    let z := direct K lab P s f k x
    Output P x k 0 f z.1 ∧ z.2 ≤ z.1.data.length * (Fintype.card L * (inner K L E f + 3)) := by
  induction k generalizing x with
  | zero =>
    exact ⟨output0 hx (fun h => (rank_pos P _ h).not_ge hk),Nat.zero_le _⟩
  | succ k ih =>
    rw [direct]
    split
    next h =>
      let e := one K lab P s f x
      have hh : high x E ≤ 2^f := by
        exact (Nat.succ_le_succ (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right mulCap_pos (by omega : 2 ≤ k+1+2)))).trans hf
      obtain ⟨hg,h1,h2,h3⟩ := one_spec K lab hi hs he hx h hh
      have hcap : e.1.rest x none ≤ (mulCap L E : ℤ) * x none := by
        simp only [Extract.rest,next,atom,mul_one]
        exact (sub_le_self _ hg.a_pos.le).trans (mul_le_mul_of_nonneg_right hg.b_cap h.le)
      obtain ⟨hr,hcnt⟩ := ih hg.valid (Nat.le_of_lt_succ (hg.drop.trans_le hk))
        (next_bound hcap hf)
      refine ⟨Output.cons hg h1 h2 hr,?_⟩
      simp only [Result.cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add h3 hcnt).trans_eq (Nat.add_comm _ _)
    next h => exact ⟨output0 hx h,Nat.zero_le _⟩

/-- Total calls for a single decomposition of the boxed polytope.
Each pass takes |L| rational linear solves with |L| columns
and strictly fewer rows. -/
def calls (K : KernelBound) (L E : Type) [Fintype L] [Fintype E] (f : ℕ) :=
  dim L * ((f+1) + Fintype.card L * (inner K L E f + 3))

theorem direct_full (K : KernelBound) (lab : Fin (Fintype.card L) ≃ L) (hi : OddIntegral P) (hs : IsSep P s) (he : Fintype.card E ≤ Fintype.card L)
    {u b : ℕ} (hu : dim L ≤ u) (hb : (x none).toNat ≤ 2^b)
    (hx : Cone P (real x)) :
    let z := direct K lab P s (precision u b) (dim L) x
    Output P x (dim L) 0 (precision u b) z.1 ∧
    z.1.factor * x none ≤ (2:ℤ)^(b+u*u) ∧
    z.1.asks = 0 ∧ z.1.tests + z.2 ≤ calls K L E (precision u b) := by
  intro z
  obtain ⟨h,hc⟩ := direct_spec K lab hi hs he hx (rank_bound P _) (digits he hu hb)
  refine ⟨h,?_,h.lp.trans (Nat.mul_zero _),?_⟩
  · have hz : (mulCap L E : ℤ)^(dim L) ≤ (2:ℤ)^(u*u) := by
      have ht : (mulCap L E)^dim L ≤ (2:ℕ)^(u*u) := by
        rw [pow_mul]
        exact (Nat.pow_le_pow_left ((cap_bits he).trans
          (Nat.pow_le_pow_right (by decide) hu)) _).trans (Nat.pow_le_pow_right (by positivity) hu)
      exact_mod_cast ht
    rw [pow_add,mul_comm (2^b)]
    have hb' : x none ≤ (2:ℤ)^b := by
      have h' : x none ≤ (↑(2^b : ℕ):ℤ) := Int.toNat_le.mp hb
      exact_mod_cast h'
    exact mul_le_mul (h.scale.2.trans hz) hb' (data_bounds hx _).1 (by positivity)
  · unfold calls
    rw [Nat.mul_add]
    exact Nat.add_le_add (h.sep.trans_le (Nat.mul_le_mul_right _ h.size))
      (hc.trans (Nat.mul_le_mul_right _ h.size))

end WTAP.Time.Decomp

#print axioms WTAP.Time.Decomp.direct_full
