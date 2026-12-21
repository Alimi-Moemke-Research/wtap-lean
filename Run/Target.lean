module

public import Run.PayTrace

@[expose] public section

/-!
Numerators for the residual miss probabilities in the joint LP.
The extra term in each request is the price times the newly
activated mass. Add it back to the source potential so the
subtraction uses only unsigned integers.
-/
namespace WTAP.Frontier.Coupling
open WTAP.Time Trimming RowCalc Turing.MultiTapeTM ComputableInPolyTime BinaryEnvelope

abbrev CapArgs := Sharing.Job × Data × List ℕ
abbrev capArgsEnc := encProd Sharing.jobEnc (encProd dataEnc (encList encNat))

private def residual (m y u req a q : ℕ) :=
  m - (y+a - (u+req+(y-(q+m))))

def capOn (z : Sharing.Job) (r : Data) (ms : List ℕ) (e : ℕ) :=
  let v := z.2.1
  let k := z.2.2.1 / (100000000 * z.1.2.1)
  let t := value r e v
  let x := ScheduleData.counts z.1.2.2 e v
  residual (ms.getD e 0) (k*t.2.1) (k*t.2.2) (k*t.1)
    (k*53222435*x.2.1) (k*53222435*x.2.2)

def caps (z : Sharing.Job) (r : Data) (ms : List ℕ) : List ℕ :=
  (List.range (edges z.1.1)).map (capOn z r ms)

theorem caps_time :
    ComputableInPolyTime (fun z : CapArgs => caps z.1 z.2.1 z.2.2) capArgsEnc (encList encNat) := by
  have x := fst capArgsEnc encUnary
  have e := snd capArgsEnc encUnary
  have z := x.fst'
  have v := z.snd'.fst'
  have k := binary_div' z.snd'.snd'.fst' (binary_mul' (const 100000000) z.fst'.snd'.fst')
  have t := listGetDWithInput (listGetDWithInput x.snd'.fst' e []) v (0,0,0)
  have c := ScheduleData.counts_time e v z.fst'.snd'.snd'
  have m := listGetDWithInput x.snd'.snd' e 0
  have y := binary_mul' k t.snd'.fst'
  have u := binary_mul' k t.snd'.snd'
  have req := binary_mul' k t.fst'
  have a := binary_mul' (binary_mul' k (const 53222435)) c.snd'.fst'
  have q := binary_mul' (binary_mul' k (const 53222435)) c.snd'.snd'
  have loss := binary_sub' y (binary_add' q m)
  have step := binary_sub' (binary_add' y a) (binary_add' (binary_add' u req) loss)
  exact listTabulate (g := fun w : CapArgs => capOn w.1 w.2.1 w.2.2)
    (edges_time (id' (encIn := capArgsEnc)).fst'.fst'.fst') (binary_sub' m step)

private theorem clipped (a b : ℕ) :
    ((a-b : ℕ):ℝ) = max ((a:ℝ)-b) 0 := by
  rcases le_total b a with h|h
  · rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]

private theorem residual_eq {m y u req a q : ℕ} {n : ℕ} (c : Counts n) (i : ℕ)
    (Y : ℝ → ℝ → ℝ) (P : ℕ → ℝ → ℝ) (x d : ℝ) (hd : 0 ≤ d)
    (hm : (m:ℝ) = d*x) (hy : (y:ℝ) = d*Y (c.r i) (c.q i))
    (hu : (u:ℝ) = d*Y (c.r i+c.a i) (c.q i)) (hr : (req:ℝ) = d*c.request μ P i)
    (ha : (a:ℝ) = d*(μ*c.d i)) (hq : (q:ℝ) = d*(μ*c.q i))
    (hp : 0 ≤ x - Sliced.gain Y μ c P i (c.a i) x) :
    d * (x - Sliced.gain Y μ c P i (c.a i) x) = residual m y u req a q := by
  rw [← max_eq_left (mul_nonneg hd hp)]
  simp only [residual,clipped,Nat.cast_add,hm,hy,hu,hr,ha,hq,Sliced.gain,drop,
    Counts.request,mul_sub,mul_add,mul_max_of_nonneg _ _ hd,mul_zero]
  congr 2
  rw [sub_add_eq_sub_sub]
  ring_nf

theorem caps_spec (I : Input) (v : Raw.Vertices I) (t : Compress.Table) (d : ℕ)
    (h : 100000000 * (table I).D ∣ d) (hd : 0 < d)
    {Y P r} (hc : Correct I Y P r) (ms : List ℕ) (D : Law (RealPiece I))
    (hm : ∀ e : Fin I.e, ((ms.getD e.val 0 : ℕ):ℝ) = d * D.miss (Trace.path I) e)
    (hpos : ∀ e, 0 ≤ D.miss (Trace.path I) e -
      Trace.gain I (Pay.gains I Y P) e v.val (D.miss (Trace.path I) e)) :
    ∃ c : Fin I.e → ℕ, caps (context I.raw,v.val,d,t) r ms = List.ofFn c ∧
      ∀ e, (d:ℝ) * (D.miss (Trace.path I) e -
        Trace.gain I (Pay.gains I Y P) e v.val (D.miss (Trace.path I) e)) = c e := by
  let z : Sharing.Job := (context I.raw,v.val,d,t)
  refine ⟨fun e => capOn z r ms e.val,?_,?_⟩
  · have he : edges z.1.1 = I.e := edges_eq I
    change (List.range (edges z.1.1)).map (capOn z r ms) = _
    rw [he]
    exact Codec.tabulate (fun _ => rfl)
  let k := d / (100000000 * (table I).D)
  have he : (k : ℝ) * (100000000 * (table I).D) = d := by
    exact_mod_cast Nat.div_mul_cancel h
  have scale : (context I.raw).2.1 = (table I).D := Selection.grid I
  intro e
  have ht : ScheduleData.counts (context I.raw).2.2 e.val v.val =
      ScheduleData.triple ((realTable I).counts e v) := realCounters I e v
  obtain ⟨_,ha,hq⟩ := (realTable_correct I).counters (Raw.realCut I) (Raw.key_injective I) e v
  have num (x : ℝ) (u : ℕ) (hu : ((realTable I).D:ℝ) * x = u) :
      ((k * 53222435 * u : ℕ) : ℝ) = d * (μ*x) := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,← hu,← he,μ]
    change (k:ℝ) * 53222435 * ((table I).D * x) = _
    ring
  obtain ⟨hr,hy,hu⟩ := hc e v
  simp only [capOn,z,scale,ht,ScheduleData.triple]
  apply residual_eq (realCounts I e) v.val Y (P e) _ d (Nat.cast_pos.mpr hd).le (hm e)
    _ _ _ (num _ _ ha) (num _ _ hq) (hpos e)
  · rw [Nat.cast_mul,hy,← mul_assoc,he]
  · rw [Nat.cast_mul,hu,← mul_assoc,he]
  · rw [Nat.cast_mul,hr,← mul_assoc,he]

#print axioms caps_time
#print axioms caps_spec
end WTAP.Frontier.Coupling
