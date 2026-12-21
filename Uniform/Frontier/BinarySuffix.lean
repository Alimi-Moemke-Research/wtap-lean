module

public import Uniform.Frontier.BinaryKernel
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
Check affine lower bounds on an arbitrary suffix of an integer array.
A position j beats every later position in the objective D*Y[j] + j*V
if and only if V/D reaches its threshold, the largest secant drop
(Y[j] - Y[t])/(t - j) over t > j. The first such position in a
suffix is a minimizer. No convexity assumption on Y is used.

Process positions from right to left, storing the suffix convex hull
on a stack. Each position is pushed once and popped at most once.
The stack supplies every threshold in a single pass, building a balanced
tree of their minima. This takes linear time and space in arithmetic
operations. A query visits only
the two boundary paths and their siblings, logarithmically many nodes.
All comparisons use integers, with D positive.
-/
namespace WTAP.BinarySuffix
private theorem cmp {a b c d D V : Int} (hb : 0 < b) (hd : 0 < d)
    (hD : 0 < D) (h : a * d ≤ c * b) (hs : c * D ≤ d * V) : a * D ≤ b * V := by
  apply le_of_mul_le_mul_left _ hd
  calc d * (a * D) = (a*d) * D := by ring
       _ ≤ (c*b)*D := mul_le_mul_of_nonneg_right h hD.le
       _ = b * (c*D) := by ring
       _ ≤ b * (d*V) := mul_le_mul_of_nonneg_left hs hb.le
       _ = d * (b*V) := by ring

private theorem floor_lt {a b c d : Int} (hb : 0 < b) (hd : 0 < d)
    (h : a / b < c / d) : a*d < b*c := by
  have ha := (Int.ediv_lt_iff_lt_mul hb).mp h
  have hc := Int.ediv_mul_le c hd.ne'
  calc a*d < (c/d*b)*d := mul_lt_mul_of_pos_right ha hd
       _ = b*(c/d*d) := by ring
       _ ≤ b*c := mul_le_mul_of_nonneg_left hc hb.le

private theorem gate_eq (D V : Int) (hd : 0 < D) (s : Slope) :
    gate D V (V/D) (floorOf s) s = passes D V s := by
  cases s with
  | low => rfl
  | frac a b =>
    rw [gate,floorOf]
    split
    · rfl
    · next ne =>
      have hb : (0:Int) < b+1 := by omega
      rcases lt_or_gt_of_ne (by simpa using ne : a/(b+1:Int) ≠ V/D) with h|h
      · simp [passes,h,(floor_lt hb hd h).le]
      · have ht := floor_lt hd hb h
        rw [mul_comm V,mul_comm D] at ht
        simp [passes,h.not_gt,ht.not_ge]

private theorem smaller_iff (x y : Slope) (D V : Int) (hd : 0 < D) :
    passes D V (smaller x y) = true ↔ passes D V x = true ∨ passes D V y = true := by
  cases x <;> cases y
  · simp [smaller,passes]
  · simp [smaller,passes]
  · simp [smaller,passes]
  rw [smaller]
  split <;> simp only [passes,decide_eq_true_eq]
  next h => exact ⟨Or.inl,fun hh => hh.elim id (cmp (by omega) (by omega) hd h)⟩
  next h => exact ⟨Or.inr,fun hh => hh.elim (cmp (by omega) (by omega) hd (le_of_not_ge h)) id⟩

def Best (Y : Array Int) (D V : Int) (j : Nat) : Prop :=
  ∀ t, j < t → t < Y.size → value Y D V j ≤ value Y D V t

private theorem secant_iff {Y : Array Int} {j k : Nat} {D V : Int} (h : j < k) :
    passes D V (secant Y j k) = true ↔ value Y D V j ≤ value Y D V k := by
  rw [secant, passes, decide_eq_true_eq]
  have e : (↑(k-j-1 : Nat) : Int)+1 = (k:Int)-j := by omega
  rw [e]
  unfold value
  constructor <;> intro hx <;> linarith

private theorem pass_drop {x y : Slope} {D V : Int} (hd : 0 < D) (h : drop x y = true)
    (hy : passes D V y = true) : passes D V x = true := by
  cases x <;> cases y <;> simp [drop, passes] at *
  exact cmp (by omega) (by omega) hd h hy

private theorem pass_keep {x y : Slope} {D V : Int} (hd : 0 < D) (h : ¬drop x y = true)
    (hx : passes D V x = true) : passes D V y = true := by
  cases x <;> cases y <;> simp [drop, passes] at *
  exact cmp (by omega) (by omega) hd h.le hx

private def Exact (Y : Array Int) (p : Point) : Prop :=
  ∀ D V : Int, 0 < D → (passes D V p.2 = true ↔ Best Y D V p.1)

private structure Hull (Y : Array Int) (j : Nat) (s : List Point) : Prop where
  sorted : s.Pairwise (fun p q => p.1 < q.1)
  valid : ∀ p ∈ s, j ≤ p.1 ∧ p.1 < Y.size ∧ Exact Y p
  lower : ∀ D V z : Int, 0 < D → (∀ p ∈ s, z ≤ value Y D V p.1) →
    ∀ k, j ≤ k → k < Y.size → z ≤ value Y D V k

/-- During insertion the new position j also participates in all queries. -/
private structure Pending (Y : Array Int) (j : Nat) (s : List Point) : Prop where
  sorted : s.Pairwise (fun p q => p.1 < q.1)
  valid : ∀ p ∈ s, j < p.1 ∧ p.1 < Y.size ∧ Exact Y p
  lower : ∀ D V z : Int, 0 < D → z ≤ value Y D V j → (∀ p ∈ s, z ≤ value Y D V p.1) →
    ∀ k, j < k → k < Y.size → z ≤ value Y D V k

private theorem pop {Y : Array Int} {j : Nat} {s : List Point} {p : Point}
    (h : Pending Y j (p::s)) (hd : drop (secant Y j p.1) p.2 = true) : Pending Y j s := by
  obtain ⟨hp,hp',he⟩ := h.valid p (.head _)
  refine ⟨h.sorted.tail, fun q hq => h.valid q (.tail _ hq), ?_⟩
  intro D V z hD hz hs
  apply h.lower _ _ _ hD hz
  simp only [List.forall_mem_cons]
  refine ⟨?_,hs⟩
  by_contra! hbad
  have hm := h.lower D V (value Y D V p.1) hD (hbad.le.trans hz)
    (by simp only [List.forall_mem_cons]
        exact ⟨le_rfl,fun q hq => hbad.le.trans (hs q hq)⟩)
  have hb : Best Y D V p.1 := fun k hk => hm k (hp.trans hk)
  exact (hbad.trans_le hz).not_ge ((secant_iff hp).mp (pass_drop hD hd ((he D V hD).mpr hb)))

private theorem tangent_spec {Y : Array Int} {j : Nat} {s : List Point} (h : Pending Y j s) :
    Exact Y (j,(tangent Y j s).1) ∧ Pending Y j (tangent Y j s).2 := by
  induction s with
  | nil =>
    refine ⟨fun D V hD => ⟨fun _ => ?_,fun _ => rfl⟩,h⟩
    exact h.lower _ _ _ hD le_rfl (by simp)
  | cons p s ih =>
    rw [tangent]
    dsimp only
    split
    · next hd => exact ih (pop h hd)
    · next hk =>
      obtain ⟨hp,hp',he⟩ := h.valid p (.head _)
      refine ⟨?_,h⟩
      intro D V hD
      change passes D V (secant Y j p.1) = true ↔ Best Y D V j
      refine ⟨fun hs => ?_,fun hb => (secant_iff hp).mpr (hb _ hp hp')⟩
      have hv := (secant_iff hp).mp hs
      have hn := (he D V hD).mp (pass_keep hD hk hs)
      apply h.lower _ _ _ hD le_rfl
      simp only [List.forall_mem_cons]
      refine ⟨hv, fun q hq => hv.trans (hn _ ?_ (h.valid q (.tail _ hq)).2.1)⟩
      exact (List.pairwise_cons.mp h.sorted).1 q hq

private theorem push {Y : Array Int} {j : Nat} {s : List Point}
    (hj : j < Y.size) (h : Hull Y (j+1) s) :
    let a := tangent Y j s
    Exact Y (j,a.1) ∧ Hull Y j ((j,a.1) :: a.2) := by
  have hh : Pending Y j s :=
    ⟨h.sorted,h.valid,fun _ _ _ hd _ hs => h.lower _ _ _ hd hs⟩
  obtain ⟨he,hp⟩ := tangent_spec hh
  refine ⟨he, List.pairwise_cons.mpr ⟨fun q hq => (hp.valid q hq).1,hp.sorted⟩,?_,?_⟩
  · simp only [List.forall_mem_cons]
    exact ⟨⟨le_rfl,hj,he⟩,fun p hq => ⟨(hp.valid p hq).1.le,(hp.valid p hq).2⟩⟩
  · intro D V z hd hs k hk hk'
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp hs
    rcases hk.eq_or_lt with rfl|hlt
    · exact ha
    · exact hp.lower D V z hd ha hb k hlt hk'

/-- The first qualifying index in a queried interval, if one exists. -/
private def Spec (P : Nat → Prop) (i a b : Nat) : Option Nat → Prop
  | none => ∀ j, a ≤ j → j ≤ b → i ≤ j → ¬P j
  | some k => a ≤ k ∧ k ≤ b ∧ i ≤ k ∧ P k ∧
      ∀ j, a ≤ j → j ≤ b → i ≤ j → P j → k ≤ j

private theorem merge {P : Nat → Prop} {a b m i : Nat} {l r : Option Nat}
    (ha : a ≤ m) (hb : m < b)
    (hl : Spec P i a m l) (hr : Spec P i (m+1) b r) : Spec P i a b (l <|> r) := by
  cases l with
  | some k =>
    obtain ⟨hk,hm,hi,hp,hmin⟩ := hl
    refine ⟨hk,by omega,hi,hp,fun j hj hj' hij hpj => ?_⟩
    by_cases h : j ≤ m
    · exact hmin j hj h hij hpj
    · omega
  | none =>
    cases r with
    | none =>
      intro j hj hj' hij hpj
      by_cases h : j ≤ m
      · exact hl j hj h hij hpj
      · exact hr j (by omega) hj' hij hpj
    | some k =>
      obtain ⟨hk,hm,hi,hp,hmin⟩ := hr
      refine ⟨by omega,hm,hi,hp,fun j hj hj' hij hpj => ?_⟩
      by_cases h : j ≤ m
      · exact False.elim (hl j hj h hij hpj)
      · exact hmin j (by omega) hj' hij hpj

/-- A valid tree recognizes all thresholds in its interval and
answers every restricted search on that interval. -/
private structure Valid (Y : Array Int) (a b : Nat) (t : Tree) : Prop where
  last : t.last = b
  index : ∀ j, a ≤ j → j ≤ b → Exact Y (j,t.atIndex j)
  accepts : ∀ D V : Int, 0 < D → ∀ j, a ≤ j → j ≤ b → Best Y D V j →
    passes D V t.lo = true
  find : ∀ D V : Int, 0 < D → ∀ i,
    Spec (Best Y D V) i a b (search i D V (V/D) t)

private theorem leaf {Y : Array Int} {a : Nat} {t : Slope} (ht : Exact Y (a,t)) :
    Valid Y a a (.leaf a t (floorOf t)) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro j haj hja
    obtain rfl : a = j := by omega
    exact ht
  · intro D V hd j ha hb hj
    have e : a = j := by omega
    subst j
    exact (ht D V hd).mpr hj
  · intro D V hd i
    rw [search, gate_eq _ _ hd]
    split
    · next h => exact ⟨le_rfl,le_rfl,h.1,(ht D V hd).mp h.2,fun _ hj _ _ _ => hj⟩
    · next h =>
      intro j hj hj' hij hpj
      obtain rfl : a = j := by omega
      exact h ⟨hij,(ht D V hd).mpr hpj⟩

private theorem join {Y : Array Int} {a b m : Nat} {l r : Tree}
    (ha : a ≤ m) (hb : m < b) (hl : Valid Y a m l) (hr : Valid Y (m+1) b r) :
    let t := smaller l.lo r.lo
    Valid Y a b (.fork b t (floorOf t) l r) := by
  have hh (D V : Int) (hd : 0 < D) (j : Nat) (hj : a ≤ j) (hj' : j ≤ b)
      (hpj : Best Y D V j) : passes D V (smaller l.lo r.lo) = true := by
    rw [smaller_iff _ _ _ _ hd]
    by_cases h : j ≤ m
    · exact Or.inl (hl.accepts D V hd _ hj h hpj)
    · exact Or.inr (hr.accepts D V hd _ (by omega) hj' hpj)
  refine ⟨rfl,?_,hh,fun D V hd i => ?_⟩
  · intro j hj hj'
    rw [Tree.atIndex,hl.last]
    split
    · exact hl.index j hj (by omega)
    · exact hr.index j (by omega) hj'
  rw [search, gate_eq _ _ hd]
  split
  · exact merge ha hb (hl.find D V hd i) (hr.find D V hd i)
  · next h =>
    intro j hj hj' hij hpj
    exact h ⟨hij.trans hj',hh D V hd j hj hj' hpj⟩

private theorem build_spec {Y : Array Int} {a n : Nat} {s : List Point}
    (hn : a+n < Y.size) (hs : Hull Y (a+n+1) s) :
    Valid Y a (a+n) (build Y a n s).1 ∧ Hull Y a (build Y a n s).2 := by
  induction n using Nat.strong_induction_on generalizing a s with
  | ind n ih =>
    cases n with
    | zero =>
      rw [build]
      obtain ⟨ht,hp⟩ := push hn hs
      exact ⟨leaf ht,hp⟩
    | succ n =>
      have he : a+n/2+1+(n-n/2) = a+(n+1) := by omega
      have hr := ih (n-n/2) (by omega) (a := a+n/2+1) (s := s)
        (by omega) (by rw [he]; exact hs)
      rw [he] at hr
      have hl := ih (n/2) (by omega) (a := a) (by omega) hr.2
      rw [build]
      exact ⟨join (by omega) (by omega) hl.1 hr.1, hl.2⟩

private theorem prepared (Y : Array Int) (hy : 0 < Y.size) :
    Valid Y 0 (0+(Y.size-1)) (prepare Y) := by
  have hh : Hull Y (0+(Y.size-1)+1) [] :=
    ⟨.nil, by simp, fun _ _ _ _ _ k hk hk' => by omega⟩
  exact (build_spec (by omega) hh).1

theorem atIndex_iff (Y : Array Int) (i : Nat) (D V : Int)
    (hd : 0 < D) (hi : i < Y.size) :
    passes D V ((prepare Y).atIndex i) = true ↔ Best Y D V i :=
  (prepared Y (by omega)).index i (by omega) (by omega) D V hd

theorem atIndex_sound (Y : Array Int) (i : Nat) (D V : Int)
    (hd : 0 < D) (hc : passes D V ((prepare Y).atIndex i) = true)
    (j : Nat) (hij : i < j) (hj : j < Y.size) :
    D * Y[i]?.getD 0 + (i : Int) * V - 0 ≤ D * Y[j] + (j : Int) * V := by
  have hi := hij.trans hj
  have h := (atIndex_iff Y i D V hd hi).mp hc j hij hj
  simpa only [value,Array.getD,dite_eq_left hi,dite_eq_left hj,
    Array.getElem?_eq_getElem hi,Option.getD_some,sub_zero] using! h

private theorem prepare_spec (Y : Array Int) (i : Nat) (D V : Int)
    (hd : 0 < D) (hy : 0 < Y.size) :
    Spec (Best Y D V) i 0 (0+(Y.size-1)) (search i D V (V/D) (prepare Y)) := by
  exact (prepared Y hy).find D V hd i

open Finset

private theorem found (Y : Array Int) (i : Nat) (D V : Int)
    (hd : 0 < D) (hi : i < Y.size) :
    ∃ k, search i D V (V/D) (prepare Y) = some k ∧ i ≤ k ∧ k < Y.size ∧
      ∀ j, i ≤ j → j < Y.size → value Y D V k ≤ value Y D V j := by
  let S := (range Y.size).filter fun j => i ≤ j
  have hn : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,le_rfl⟩⟩
  obtain ⟨m,hm,hmin⟩ := exists_min_image S (value Y D V) hn
  obtain ⟨hm',him⟩ := mem_filter.mp hm
  have hms := mem_range.mp hm'
  have hb : Best Y D V m := fun t hmt ht =>
    hmin t (mem_filter.mpr ⟨mem_range.mpr ht,him.trans hmt.le⟩)
  have hs : Spec (Best Y D V) i 0 (0+(Y.size-1)) (search i D V (V/D) (prepare Y)) :=
    prepare_spec Y i D V hd (by omega)
  cases h : search i D V (V/D) (prepare Y) with
  | none =>
    rw [h] at hs
    exact False.elim (hs m (by omega) (by omega) him hb)
  | some k =>
    rw [h] at hs
    obtain ⟨_,hk,hik,hb',hle⟩ := hs
    refine ⟨k,rfl,hik,by omega,fun j hij hj => ?_⟩
    refine le_trans ?_ (hmin j (mem_filter.mpr ⟨mem_range.mpr hj,hij⟩))
    rcases (hle m (by omega) (by omega) him hb).eq_or_lt with he|hlt
    · rw [he]
    · exact hb' m hlt hms

theorem correct (Y : Array Int) (i : Nat) (F D V : Int) (hd : 0 < D) :
    check Y (prepare Y) i F D V = true ↔
      ∀ j, i ≤ j → j < Y.size → F ≤ value Y D V j := by
  unfold check
  split
  · exact ⟨fun _ j hj hj' => by omega,fun _ => rfl⟩
  · next hi =>
    obtain ⟨k,hk,hik,hks,hmin⟩ := found Y i D V hd (lt_of_not_ge hi)
    rw [hk]
    simp only [decide_eq_true_eq]
    exact ⟨fun h j hj hj' => h.trans (hmin j hj hj'),fun h => h k hik hks⟩

theorem sound_getD (Y : Array Int) (i : Nat) (F D V : Int) (hd : 0 < D)
    (hc : check Y (prepare Y) i F D V = true) (j : Nat) (hij : i ≤ j) (hj : j < Y.size) :
    F ≤ D * Y.getD j 0 + (j : Int) * V :=
  (correct Y i F D V hd).mp hc j hij hj

theorem sound (Y : Array Int) (i : Nat) (F D V : Int) (hd : 0 < D)
    (hc : check Y (prepare Y) i F D V = true) (j : Nat) (hij : i ≤ j) (hj : j < Y.size) :
    F ≤ D * Y[j] + (j : Int) * V := by
  have he := sound_getD Y i F D V hd hc j hij hj
  rw [Array.getD,dite_eq_left hj] at he
  exact he

theorem strip_iff (Y : Array Int) (T : Tree) (i : Nat) (P D V : Int) :
    strip Y T i P D V = true ↔
      check Y T (i+1) (D * Y.getD i 0 + (i:Int)*V - P) D V = true := by
  unfold strip check
  split
  · rfl
  · cases search (i+1) D V (V/D) T with
    | none => rfl
    | some j =>
      simp only [decide_eq_true_eq]
      unfold value
      constructor <;> intro h <;> linarith

theorem strip_sound (Y : Array Int) (i : Nat) (P D V : Int) (hd : 0 < D)
    (hc : strip Y (prepare Y) i P D V = true)
    (j : Nat) (hij : i < j) (hj : j < Y.size) :
    D * Y[i]?.getD 0 + (i : Int) * V - P ≤ D * Y[j] + (j : Int) * V := by
  have hi := hij.trans hj
  have h := sound Y _ _ _ _ hd ((strip_iff _ _ _ _ _ _).mp hc) j hij hj
  simpa only [Array.getD,dite_eq_left hi,Array.getElem?_eq_getElem hi,Option.getD_some] using! h

end WTAP.BinarySuffix
#print axioms WTAP.BinarySuffix.correct
#print axioms WTAP.BinarySuffix.sound
