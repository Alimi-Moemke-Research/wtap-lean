module

public import Uniform.Frontier.RealDecompRay

@[expose] public section

/-! Integer implementation of the decomposition loop. The outcome weights
all use the same denominator. Each new denominator multiplier is obtained
from the actual separating row found by the loop. -/
namespace WTAP.Time.Decomp
open Finset Local Local.Separation
variable {L E : Type} [Fintype L] [Fintype E] [DecidableEq E] [DecidableEq L]

structure Result (L : Type) where
  data : List (Finset L × ℤ)
  factor : ℤ
  asks : ℕ
  tests : ℕ

def result0 (L : Type) : Result L := ⟨[],1,0,0⟩

def Result.cons (e : Extract L) (r : Result L) : Result L :=
  ⟨(e.S,e.a*r.factor)::r.data,e.b*r.factor,e.asks+r.asks,e.tests+r.tests⟩

def run (P : L → Finset E) (O : Oracles L E) (ls : List L) (f : ℕ) :
    ℕ → Data L → Result L
  | 0, _ => result0 L
  | k+1, x =>
    if 0 < x none then
      let e := take P O ls f x
      (run P O ls f k (e.rest x)).cons e
    else result0 L

def Result.weight (r : Result L) (i : Option L) : ℤ :=
  (r.data.map (fun t => t.2 * atom t.1 i)).sum

structure Output (P : L → Finset E) (x : Data L) (k n f : ℕ) (r : Result L) : Prop where
  size : r.data.length ≤ k
  scale : 0 < r.factor ∧ r.factor ≤ (mulCap L E : ℤ)^k
  valid : ∀ t ∈ r.data, 0 < t.2 ∧ ∀ e, Hits P t.1 e
  equation : ∀ i, r.weight i = r.factor * x i
  lp : r.asks = r.data.length * n
  sep : r.tests = r.data.length * (f+1)

variable {P : L → Finset E} {O : Oracles L E} {x : Data L} {k f n : ℕ}

theorem output0 (hx : Cone P (real x)) (h : ¬ 0 < x none) :
    Output P x k n f (result0 L) := by
  refine ⟨by simp [result0],⟨by simp [result0],?_⟩,by simp [result0],?_,
    by simp [result0],by simp [result0]⟩
  · exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ mulCap L E from mulCap_pos))
  · intro i
    have hh := data_bounds hx i
    have hi : x i = 0 := by omega
    simp [Result.weight,result0,hi]

theorem Output.cons {r : Result L} {e : Extract L}
    (h : Good P x e) (ha : e.asks = n) (hb : e.tests = f+1)
    (ih : Output P (e.rest x) k n f r) : Output P x (k+1) n f (r.cons e) := by
  refine ⟨Nat.succ_le_succ ih.size,⟨mul_pos h.b_pos ih.scale.1,?_⟩,?_,?_,?_,?_⟩
  · rw [pow_succ']
    exact mul_le_mul h.b_cap ih.scale.2 ih.scale.1.le (Int.natCast_nonneg _)
  · intro t ht
    rcases List.mem_cons.mp ht with he|ht
    · subst t
      exact ⟨mul_pos h.a_pos ih.scale.1,h.cover⟩
    · exact ih.valid _ ht
  · intro i
    change (e.a*r.factor)*atom e.S i + r.weight i = (e.b*r.factor) * x i
    rw [ih.equation]
    simp only [Extract.rest,next]
    ring
  · simp [Result.cons,ha,ih.lp,add_mul,add_comm]
  · simp [Result.cons,hb,ih.sep,add_mul,add_comm]

theorem run_spec (hi : OddIntegral P) (ho : Correct P O) (ls : List L) (hl : ∀ l, l ∈ ls)
    (hx : Cone P (real x)) (hk : rank P x ≤ k)
    (hf : (mulCap L E)^(k+2) * (x none).toNat + 1 ≤ 2^f) :
    Output P x k ls.length f (run P O ls f k x) := by
  induction k generalizing x with
  | zero =>
    exact output0 hx (fun h => (rank_pos P _ h).not_ge hk)
  | succ k ih =>
    rw [run]
    split
    next h =>
      let e := take P O ls f x
      have hh : high x E ≤ 2^f := by
        exact (Nat.succ_le_succ (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right mulCap_pos (by omega : 2 ≤ k+1+2)))).trans hf
      obtain ⟨he,h1,h2⟩ := take_spec hi ho hx h ls hl hh
      have hm : (e.rest x none).toNat ≤ mulCap L E * (x none).toNat := by
        have hg : e.b ≤ mulCap L E := he.b_cap
        have ha : 0 < e.a := he.a_pos
        have hb : e.rest x none ≤ (mulCap L E : ℤ) * x none := by
          simp only [Extract.rest,next,atom,mul_one]
          exact (sub_le_self _ ha.le).trans (mul_le_mul_of_nonneg_right hg h.le)
        rw [Int.toNat_le]
        simpa [Int.toNat_of_nonneg h.le] using hb
      refine Output.cons he h1 h2 (ih he.valid (Nat.le_of_lt_succ (he.drop.trans_le hk)) ?_)
      apply le_trans _ hf
      rw [show k+1+2 = k+2+1 from rfl, pow_succ _ (k+2),mul_assoc]
      exact Nat.succ_le_succ (Nat.mul_le_mul_left _ hm)
    next h => exact output0 hx h

private theorem cap_aux (n : ℕ) : 1 + n*(n+1) ≤ 2^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ _ (n+1)]
    cases n
    · decide
    · rename_i r
      cases r
      · decide
      · nlinarith

omit [DecidableEq E] [DecidableEq L] in
theorem cap_bits (he : Fintype.card E ≤ Fintype.card L) : mulCap L E ≤ 2^dim L :=
  (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ he)) 1).trans (cap_aux _)

def precision (u b : ℕ) := b + u*(u+2) + 1

omit [DecidableEq E] [DecidableEq L] in
theorem digits {u b : ℕ} (he : Fintype.card E ≤ Fintype.card L)
    (hu : dim L ≤ u) (hb : (x none).toNat ≤ 2^b) :
    (mulCap L E)^(dim L+2) * (x none).toNat + 1 ≤ 2^precision u b := by
  unfold precision
  rw [pow_succ _ (b+_)]
  have hs : (mulCap L E)^(dim L+2) * (x none).toNat ≤ 2^(b+u*(u+2)) := by
    rw [pow_add 2,mul_comm (2^b),pow_mul]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left ((cap_bits he).trans
      (Nat.pow_le_pow_right (by decide) hu)) _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.add_le_add_right hu 2))) hb
  have hp : 0 < 2^(b+u*(u+2)) := by positivity
  omega

theorem solve_spec (hi : OddIntegral P) (ho : Correct P O) (ls : List L) (hl : ∀ l, l ∈ ls)
    {u b : ℕ} (he : Fintype.card E ≤ Fintype.card L)
    (hu : dim L ≤ u) (hb : (x none).toNat ≤ 2^b)
    (hx : Cone P (real x)) :
    let r := run P O ls (precision u b) (dim L) x
    Output P x (dim L) ls.length (precision u b) r ∧
    r.factor * x none ≤ (2:ℤ)^(b+u*u) := by
  intro r
  have h : Output P x (dim L) ls.length (precision u b) r :=
    run_spec hi ho ls hl hx (rank_bound P _) (digits he hu hb)
  refine ⟨h,?_⟩
  have hz : (mulCap L E : ℤ)^(dim L) ≤ (2:ℤ)^(u*u) := by
    have hs : (mulCap L E)^dim L ≤ (2:ℕ)^(u*u) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left ((cap_bits he).trans
        (Nat.pow_le_pow_right (by decide) hu)) _).trans (Nat.pow_le_pow_right (by positivity) hu)
    exact_mod_cast hs
  rw [pow_add,mul_comm (2^b)]
  have hb' : x none ≤ (2:ℤ)^b := by
    have h' : x none ≤ (↑(2^b : ℕ):ℤ) := Int.toNat_le.mp hb
    exact_mod_cast h'
  exact mul_le_mul (h.scale.2.trans hz) hb' (data_bounds hx _).1 (by positivity)

end WTAP.Time.Decomp

#print axioms WTAP.Time.Decomp.solve_spec
