module

public import Uniform.Frontier.RealDecompCone

@[expose] public section

/-!
Only two routines are supplied. The first is ordinary LP feasibility on
the intersection of two transformed copies of the boxed odd-cut LP with
coordinate equalities. The other returns a single violated homogeneous row.
A greedy sequence of bit fixes suffices to find a vertex. The ray leaving
that vertex uses only the second routine.
-/

namespace WTAP.Time.Decomp
open Finset Local Local.Separation
variable {L E : Type} [Fintype L] [Fintype E] [DecidableEq E]

structure Oracles (L E : Type) where
  ask : Data L → List (L × Bool) → Bool
  sep : Data L → Option (Row L E)

structure Correct (P : L → Finset E) (O : Oracles L E) : Prop where
  feasible : ∀ x q, O.ask x q = true ↔ Query P x q
  accept : ∀ x, O.sep x = none → Cone P (real x)
  reject : ∀ x r, O.sep x = some r → row P r (real x) < 0

def fill (O : Oracles L E) (x : Data L) :
    List L → List (L × Bool) → List (L × Bool) × ℕ
  | [], q => (q,0)
  | l :: ls, q =>
    let b := !(O.ask x ((l,false)::q))
    let res := fill O x ls ((l,b)::q)
    (res.1, res.2 + 1)

variable {P : L → Finset E} {O : Oracles L E} {x : Data L}

theorem fill_spec (hi : OddIntegral P) (ho : Correct P O) (hx : Cone P (real x))
    (ls : List L) (q : List (L × Bool)) (hq : Query P x q) :
    let a := fill O x ls q
    a.2 = ls.length ∧ Query P x a.1 ∧
      (∀ c ∈ q, c ∈ a.1) ∧ (∀ l ∈ ls, ∃ b, (l,b) ∈ a.1) ∧ a.1.length = q.length + ls.length := by
  induction ls generalizing q with
  | nil => simp [fill,hq]
  | cons l ls ih =>
    let b := !(O.ask x ((l,false)::q))
    have hb : Query P x ((l,b)::q) := by
      unfold b
      cases he : O.ask x ((l,false)::q) with
      | true => exact (ho.feasible _ _).mp he
      | false =>
        obtain ⟨S,hs,hfix,_⟩ := query_integral hi hx hq
        have h : l ∈ S := by
          by_contra hn
          have hc : Query P x ((l,false)::q) := by
            refine ⟨_,hs,fun c h => ?_⟩
            rcases List.mem_cons.mp h with rfl|hc
            · simp [point,hn]
            · exact hfix _ hc
          exact Bool.false_ne_true (he.symm.trans ((ho.feasible _ _).mpr hc))
        refine ⟨_,hs,fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl|h'
        · simp [point,h]
        · exact hfix _ h'
    obtain ⟨ha,hb',hc,hd,he⟩ := ih _ hb
    simp only [fill,List.length_cons]
    refine ⟨congrArg (· + 1) ha,hb',fun c h => hc c (List.mem_cons_of_mem _ h),?_,?_⟩
    · intro t h
      rcases List.mem_cons.mp h with rfl|ht
      · exact ⟨b,hc _ List.mem_cons_self⟩
      · exact hd _ ht
    · rw [show (!O.ask x ((l,false)::q)) = b from rfl,he,List.length_cons]
      omega

section Pick
variable [DecidableEq L]

def readSet (q : List (L × Bool)) : Finset L :=
  univ.filter (fun l => (l,true) ∈ q)

def pick (O : Oracles L E) (x : Data L) (ls : List L) : Finset L × ℕ :=
  let a := fill O x ls []
  (readSet a.1,a.2)

theorem pick_spec (hi : OddIntegral P) (ho : Correct P O) (hx : Cone P (real x))
    (h : 0 < x none) (ls : List L) (hl : ∀ l, l ∈ ls) :
    (pick O x ls).2 = ls.length ∧
    Face P x (point (pick O x ls).1) ∧ ∀ e, Hits P (pick O x ls).1 e := by
  obtain ⟨ha,hb,_,hc,_⟩ := fill_spec hi ho hx ls [] (query_start hx h)
  obtain ⟨S,hs,hfix,hcov⟩ := query_integral hi hx hb
  have he : readSet (fill O x ls []).1 = S := by
    ext l
    simp only [readSet,mem_filter,mem_univ,true_and]
    constructor
    · intro hl'
      by_contra hn
      have hh := hfix _ hl'
      simp [point,hn] at hh
    · intro hh
      obtain ⟨b,hb⟩ := hc l (hl l)
      cases b
      · have ht := hfix _ hb
        simp [point,hh] at ht
      · exact hb
  unfold pick
  dsimp only
  rw [he]
  exact ⟨ha,hs,hcov⟩

end Pick

def evalZ (P : L → Finset E) (x : Data L) : Row L E → ℤ
  | .inl i => x i
  | .inr (.inl l) => x none - x (some l)
  | .inr (.inr (.inl e)) => (∑ l, if e ∈ P l then x (some l) else 0) - x none
  | .inr (.inr (.inr B)) =>
      (∑ l, (coeff P B.val l : ℤ) * x (some l)) - (B.val.card + 1) * x none

omit [Fintype E] in
theorem cast_eval (P : L → Finset E) (x : Data L) (r : Row L E) :
    (evalZ P x r : ℝ) = row P r (real x) := by
  rcases r with i|l|e|B <;> simp [evalZ,row_apply,real,value,Local.load]

def next (x u : Data L) (b a : ℤ) : Data L := fun i => b*x i - a*u i

omit [Fintype L] in
theorem real_next (x u : Data L) (b a : ℤ) :
    real (next x u b a) = (b:ℝ) • real x - (a:ℝ) • real u := by
  ext i
  simp [real,next]

omit [Fintype E] in
theorem evalZ_next (P : L → Finset E) (x u : Data L) (b a : ℤ) (r : Row L E) :
    evalZ P (next x u b a) r = b * evalZ P x r - a * evalZ P u r := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,cast_eval,cast_eval,cast_eval,real_next,map_sub,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul]

/-- Binary search. The second returned integer counts actual tests. -/
def bisect (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, l, _ => (l,0)
  | f+1, l, h =>
    let m := (l+h)/2
    let r := if test m then bisect test f m h else bisect test f l m
    (r.1,r.2+1)

theorem bisect_spec (test : ℕ → Bool) (f l h : ℕ)
    (hl : test l = true) (hh : test h = false) (hle : l < h) (hd : h ≤ l + 2^f) :
    let a := bisect test f l h
    l ≤ a.1 ∧ a.1 < h ∧ test a.1 = true ∧ test (a.1+1) = false ∧ a.2 = f := by
  induction f generalizing l h with
  | zero =>
    simp only [pow_zero] at hd
    have e : l+1 = h := by omega
    simp [bisect,hl,hh,e,hle]
  | succ f ih =>
    rw [pow_succ] at hd
    let m := (l+h)/2
    change l ≤ _ ∧ _
    simp only [bisect]
    cases he : test m with
    | true =>
      rw [show (l+h)/2 = m from rfl, ite_eq_left rfl]
      have hmh : m < h := by unfold m; omega
      obtain ⟨a,b,c,d,e⟩ := ih m h he hh hmh (by unfold m; omega)
      exact ⟨le_trans (by unfold m; omega) a,b,c,d,congrArg (· + 1) e⟩
    | false =>
      rw [show (l+h)/2 = m from rfl, ite_eq_right Bool.false_ne_true]
      have hlm : l < m := by
        by_contra hn
        have hem : m = l := by unfold m at *; omega
        rw [hem,hl] at he
        contradiction
      obtain ⟨a,b,c,d,e⟩ := ih l m hl he hlm (by unfold m; omega)
      exact ⟨a,lt_trans b (by unfold m; omega),c,d,congrArg (· + 1) e⟩

end WTAP.Time.Decomp

#print axioms WTAP.Time.Decomp.cast_eval
#print axioms WTAP.Time.Decomp.bisect_spec
