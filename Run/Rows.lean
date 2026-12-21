module

public import Run.RowsFlow

@[expose] public section

/-! Polynomial-time computation of the schedule requests and both endpoint
potentials for the full compact bound. All three integers use the common
denominator 100000000 times the denominator of the portion table. -/
namespace WTAP.Frontier.RowCalc
open WTAP.Time ScheduleData Trimming Turing.MultiTapeTM ComputableInPolyTime
open BinaryEnvelope Finset

def curves (t : Slices) (j : Bool) :=
  List.ofFn fun b : Fin t.base.B => wire (t.base.pay b.val j)

def bonusRow (t : Slices) (a : Key) :=
  (if a.2 then curves t true else curves t false).getD a.1 []

def prior (x : Context) (e i : ℕ) :=
  ((List.range i).map fun j => (counts x.2.2 e j).1).sum

def cell (t : Slices) (x : Context) (e i : ℕ) : ℕ × ℕ × ℕ :=
  let c := counts x.2.2 e i
  let r := prior x e i
  let P := bonusRow t (route t x i e)
  let u := 53222435
  (u*c.2.1 + min (u*c.1) (eval t.base.M P x.2.1 c.2.2),
    Ynum t x.2.1 c.2.2 r,Ynum t x.2.1 c.2.2 (r+c.1))

def program (t : Slices) (x : Context) : RowCalc.Data :=
  (List.range (edges x.1)).map fun e => (List.range (vertices x)).map (cell t x e)

section Cost
variable {γ : Type} {src : γ ↪ Tape} {x : γ → Context} {i e : γ → ℕ}
    (t : Slices)

theorem bonusRow_time {a : γ → Key} (ha : ComputableInPolyTime a src keyEnc) :
    ComputableInPolyTime (fun z => bonusRow t (a z)) src curveEnc :=
  listGetDWithInput (encA := curveEnc)
    (ha.snd'.ite (const (curves t true)) (const (curves t false))) ha.fst' []

variable (hx : ComputableInPolyTime x src contextEnc) (he : ComputableInPolyTime e src encUnary)
    (hi : ComputableInPolyTime i src encUnary)

include hx he hi
theorem prior_time :
    ComputableInPolyTime (fun z => prior (x z) (e z) (i z)) src encNat := by
  have p := fst src encUnary
  exact binary_sum.comp (listTabulate (g := fun z j => (counts (x z).2.2 (e z) j).1) hi
    (counts_time (he.comp p) (snd _ _) (hx.snd'.snd'.comp p)).fst')

theorem cell_time :
    ComputableInPolyTime (fun z => cell t (x z) (e z) (i z)) src entryEnc := by
  have c := counts_time he hi hx.snd'.snd'
  have r := prior_time hx he hi
  have a := route_time hx hi he t
  have hp := eval_time t.base.M (bonusRow_time t a) hx.snd'.fst' c.snd'.snd'
  have req := binary_add' (binary_mul' (const 53222435) c.snd'.fst')
    (min_time (binary_mul' (const 53222435) c.fst') hp)
  exact req.prod ((Ynum_time t hx.snd'.fst' c.snd'.snd' r).prod
    (Ynum_time t hx.snd'.fst' c.snd'.snd' (binary_add' r c.fst')))

end Cost

theorem program_time (t : Slices) : ComputableInPolyTime (program t) contextEnc dataEnc := by
  have p := fst contextEnc encUnary
  have q := fst (encProd contextEnc encUnary) encUnary
  have e := snd contextEnc encUnary
  have h := cell_time t (p.comp q) (e.comp q) (snd _ _)
  exact listTabulate (g := fun z : Context => fun k =>
    (List.range (vertices z)).map (cell t z k))
    (edges_time (id' (encIn := contextEnc)).fst')
    (listTabulate (g := fun z : Context × ℕ => cell t z.1 z.2) (vertices_time.comp p) h)

section Correctness
variable (I : Input) (e : Fin I.e)

theorem counter_spec (i : Fin I.N) :
    let c := realCounts I e
    let a := counts (context I.raw).2.2 e.val i.val
    ((table I).D:ℝ) * c.a i = a.1 ∧ ((table I).D:ℝ) * c.d i = a.2.1 ∧
      ((table I).D:ℝ) * c.q i = a.2.2 := by
  have h := realCounts_spec I e i
  dsimp only at h
  rw [show (materialize I.raw).1 = (table I).D by rw [materialize_spec]] at h
  exact h

theorem prior_spec (i : ℕ) (hi : i ≤ I.N) :
    ((table I).D:ℝ) * (realCounts I e).r i = prior (context I.raw) e.val i := by
  induction i with
  | zero => simp [prior,(realCounts I e).r0]
  | succ i ih =>
    rw [(realCounts I e).birth i hi,mul_add,ih (by omega),(counter_spec I e ⟨i,hi⟩).1]
    simp only [prior,List.range_succ,List.map_append,List.map_singleton,List.sum_append,
      List.sum_singleton,Nat.cast_add]

theorem value_spec (t : Slices) (i : Fin I.N) :
    value (program t (context I.raw)) e.val i.val = cell t (context I.raw) e.val i.val := by
  rw [value,program,Selection.size,vertices_spec]
  simp [List.getD_eq_getElem?_getD]

theorem bonusRow_spec {t : Slices} {a : Key} (h : a.1 < t.base.B) :
    bonusRow t a = wire (t.base.pay a.1 a.2) := by
  obtain ⟨b,j⟩ := a
  change b < t.base.B at h
  cases j <;> simp [bonusRow,curves,List.getD_eq_getElem?_getD,h]

variable {t : Slices} {s : ℕ → Bool → Side g}

private theorem request_calc {n D a d p : ℕ} {c : WTAP.Counts n}
    (P : ℕ → ℝ → ℝ) (i : Fin n) (ha : (D:ℝ)*c.a i = a) (hd : (D:ℝ)*c.d i = d)
    (hp : (p:ℝ) = 100000000 * (D:ℝ) * P i (c.q i)) :
    ((53222435*d + min (53222435*a) p : ℕ):ℝ) =
      100000000 * (D:ℝ) * c.request μ P i := by
  rw [WTAP.Counts.request,mul_add,mul_min_of_nonneg _ _ (by positivity),
    Nat.cast_add,Nat.cast_min,Nat.cast_mul,Nat.cast_mul,← hd,← ha,hp]
  norm_num [μ]
  congr 1
  · ring
  · congr 1
    ring

theorem correct (ht : Checked t) (hs : Prices t s) (hd : Degree I) :
    Correct I t.Y (fun e i => price t (code t I e i)) (program t (context I.raw)) := by
  intro j i
  let c := realCounts I j
  let key := code t I j i.val
  obtain ⟨hb,_⟩ := code_valid I ht hs hd j i
  obtain ⟨ha,hact,hq⟩ := counter_spec I j i
  have hn := c.qn _ i.isLt
  have he := c.cap _ i.isLt
  have hr : c.r i ≤ 1 := (le_add_of_nonneg_right (c.an _ i.isLt)).trans he
  have hq' := (c.qr _ i.isLt).trans hr
  have hp := eval_spec (n := t.base.M) (C := t.base.C) _ (ht.wire_nonneg hb key.2) ht.ok.head.2.2.1 ht.ok.head.2.2.2.1
    (table I).positive hq' hq
  have hz := prior_spec I j i.val i.isLt.le
  have hsum : ((table I).D:ℝ) * (c.r i + c.a i) = ↑(prior (context I.raw) j.val i.val +
      (counts (context I.raw).2.2 j.val i.val).1) := by
    rw [mul_add,Nat.cast_add,hz,ha]
  have hy := Ynum_spec ht.ok ht.nonneg (table I).positive hn hr hq hz
  have hy' := Ynum_spec ht.ok ht.nonneg (table I).positive hn he hq hsum
  have hscaled : (t.base.C:ℝ) = 100000000 := by rw [ht.scale]; norm_num
  rw [hscaled] at hp hy hy'
  dsimp only
  rw [value_spec I j t i,cell]
  dsimp only
  unfold code at hb
  rw [Selection.grid I,bonusRow_spec hb]
  exact ⟨request_calc (c := c) (fun u => price t (code t I j u)) i ha hact hp,hy,hy'⟩

end Correctness

/-- A single deterministic polynomial-time procedure produces the exact
numerical data for the binary visit on every admissible input. -/
theorem exists_program :
    ∃ f : Context → RowCalc.Data, ComputableInPolyTime f contextEnc dataEnc ∧ Valid f := by
  obtain ⟨t,ht⟩ := checked_exists
  obtain ⟨s,hs⟩ := ht.prices
  refine ⟨program t,program_time t,t.Y,ht.certificate,?_⟩
  intro I hd
  exact ⟨_,_,computed_rows I ht hs hd,correct I ht hs hd⟩

#print axioms exists_program
end WTAP.Frontier.RowCalc
