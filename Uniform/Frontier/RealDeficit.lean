module

public import Uniform.Frontier.RealSchedulesCore
public import Uniform.Frontier.RealElementary

@[expose] public section


/-!
The deficit and marginal estimates from WTAP.Deficit, using the
initial law and miss-probability bounds from WTAP.Model.
-/
noncomputable section
namespace WTAP
open Finset
open scoped Classical

section
variable {E L : Type} [Fintype L]

def Rounding (path : L → Finset E) (x : L → ℝ) (β : ℝ) : Prop :=
  ∃ D : Law L, (∀ s, 0 < D.p s → cover path s) ∧ ∀ l, D.marg l ≤ β * x l

def Law.empty (L : Type) [Fintype L] : Law L where
  p s := if s = ∅ then 1 else 0
  nonneg s := by split <;> norm_num
  total := by simp

theorem Law.zero_marg (l : L) : (Law.empty L).marg l = 0 := by
  apply sum_eq_zero
  intro s _
  by_cases hs : s = ∅ <;> simp [hs, Law.empty]

theorem Law.miss_start (path : L → Finset E) (e : E) :
    (Law.empty L).miss path e = 1 := by
  rw [← (Law.empty L).total]
  apply sum_congr rfl
  intro s _
  by_cases hs : s = ∅ <;> simp [Law.empty, hs, covered]

theorem Law.miss_nonneg (D : Law L) (path : L → Finset E) (e : E) :
    0 ≤ D.miss path e :=
  sum_nonneg fun s _ => by split <;> first | exact le_rfl | exact D.nonneg s

theorem Law.miss_le_one (D : Law L) (path : L → Finset E) (e : E) :
    D.miss path e ≤ 1 := by
  rw [← D.total]
  exact sum_le_sum fun s _ => by split <;> first | exact le_rfl | exact D.nonneg s

theorem Law.everywhere (D : Law L) {path : L → Finset E}
    (h : ∀ e, D.miss path e ≤ 0) : ∀ s, 0 < D.p s → cover path s := by
  intro s hs e
  by_contra hm
  let f := fun t => if covered path t e then (0 : ℝ) else D.p t
  have hn : ∀ t ∈ (univ : Finset (Finset L)), 0 ≤ f t := by
    intro t _
    unfold f
    split <;> first | exact le_rfl | exact D.nonneg t
  have hp : f s ≤ 0 := (single_le_sum hn (mem_univ s)).trans (h e)
  exact (not_le_of_gt hs) (by simpa [f,hm] using hp)

end

/-- A reflected recursion forgets a previous surplus. At every stopping
time its value is bounded by the sum from a single earlier time. -/
theorem one_suffix (δ b : ℕ → ℝ) (start : δ 0 ≤ 0) (n : ℕ)
    (step : ∀ i < n, δ (i+1) ≤ max (δ i) 0 + b i) :
    ∃ j ≤ n, δ n ≤ tailSum n j b := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simpa [tailSum] using start⟩
  | succ n ih =>
    have h := step n (by omega)
    rcases le_total (δ n) 0 with hn | hn
    · refine ⟨n, by omega, ?_⟩
      have z : tailSum n n b = 0 := by
        apply sum_eq_zero
        intro i hi
        exact ite_eq_right (not_le.mpr (mem_range.mp hi))
      rw [max_eq_right hn, zero_add] at h
      simpa only [tailSum, sum_range_succ, ite_eq_left (le_refl n),
        show (∑ i ∈ range n, if n ≤ i then b i else 0) = 0 from z, zero_add] using h
    · obtain ⟨j,hj,hδ⟩ := ih (fun i hi => step i (by omega))
      refine ⟨j, by omega, ?_⟩
      rw [max_eq_left hn] at h
      unfold tailSum
      rw [sum_range_succ,ite_eq_left hj]
      exact h.trans (add_le_add_left hδ _)

theorem residual_error {G : ℝ → ℝ} (h : Monotone G)
    (hr : Monotone (fun z => z - G z)) (D T : ℝ) :
    D - G D - (T - G T) ≤ max (D - T) 0 := by
  rcases le_total D T with hdt|htd
  · exact (sub_nonpos.mpr (hr hdt)).trans (le_max_right _ _)
  · apply le_trans _ (le_max_left _ _)
    linarith only [h htd]

/-- The suffix condition is used exactly once. Truncated repairs also
work. If the final deficit is positive, no earlier truncation was active. -/
theorem terminal_deficit (n : ℕ) (D T B R : ℕ → ℝ) (G : ℕ → ℝ → ℝ) (k : ℝ)
    (start : D 0 ≤ T 0) (terminal : T n ≤ -k)
    (mono : ∀ i < n, D (i+1) ≤ D i)
    (gain : ∀ i < n, Monotone (G i))
    (res : ∀ i < n, Monotone (fun z => z - G i z))
    (prog : ∀ i < n, D (i+1) ≤ max (D i - G i (D i) - B i) 0)
    (goal : ∀ i < n, T i - G i (T i) - R i ≤ T (i+1))
    (suffix : ∀ j ≤ n, tailSum n j (fun i => R i - B i) ≤ k) :
    D n ≤ 0 := by
  by_contra! h
  have pos : ∀ i ≤ n, 0 < D i := by
    intro i hi
    have aux : ∀ t, i ≤ t → t ≤ n → D t ≤ D i := by
      intro t ht
      induction ht with
      | refl => exact fun _ => le_rfl
      | step ht ih =>
        intro htn
        exact (mono _ htn).trans (ih (by omega))
    exact lt_of_lt_of_le h (aux n hi le_rfl)
  let δ := fun i => D i - T i
  have step : ∀ i < n, δ (i+1) ≤ max (δ i) 0 + (R i - B i) := by
    intro i hi
    have hh := prog i hi
    have hd := (le_max_iff.mp hh).resolve_right (not_le.mpr (pos (i+1) hi))
    have he := residual_error (gain i hi) (res i hi) (D i) (T i)
    dsimp [δ]
    linarith only [hd, he, goal i hi]
  obtain ⟨j,hj,herr⟩ := one_suffix δ (fun i => R i - B i) (sub_nonpos.mpr start) n step
  have last : D n - T n ≤ k := herr.trans (suffix j hj)
  linarith only [last,terminal,h]


variable {n : ℕ}

/-- The single-edge form of Proposition 3.2. The target can become negative. -/
theorem criterion (c : Counts n) (D : ℕ → ℝ) (μ k : ℝ)
    (P : ℕ → ℝ → ℝ) (Φ : ℕ → ℝ → ℝ → ℝ) (B : ℕ → ℝ)
    (exec : Progress c D μ k P Φ B) (hd : D 0 ≤ 1)
    (gain : ∀ i < n, Monotone (Φ i (c.a i)))
    (res : ∀ i < n, Monotone (fun z => z - Φ i (c.a i) z))
    (Y : ℝ → ℝ) (y0 : 1 ≤ Y 0) (y1 : Y 1 ≤ μ-k)
    (test : ∀ i < n, Y (c.r i) - Φ i (c.a i) (Y (c.r i) - μ*c.q i)
                - min (μ*c.a i) (P i (c.q i)) ≤ Y (c.r i + c.a i)) :
    D n ≤ 0 := by
  let T := fun i => Y (c.r i) - μ*c.q i
  apply terminal_deficit n D T B (c.request μ P) (fun i => Φ i (c.a i)) k
    _ _ exec.mono gain res exec.repair _ exec.schedule
  · simpa [T,c.r0,c.q0] using hd.trans y0
  · simp only [T,c.r1,c.q1]
    linarith
  · intro i hi
    simp only [T,c.birth i hi,c.activation i hi,Counts.request]
    linarith only [test i hi]

theorem elementary_deficit (c : Counts n) (D B : ℕ → ℝ) (hd : D 0 ≤ 1)
    (exec : Progress c D 0.646 0.05 (fun _ q => 0.05*q)
      (fun _ a z => a * Elementary.W z) B) :
    D n ≤ 0 := by
  have ha (i : ℕ) (hi : i < n) : c.a i ≤ 1 := by
    linarith only [c.qn i hi, c.qr i hi, c.cap i hi]
  apply criterion _ _ _ _ _ _ _ exec hd
    (fun i hi => Elementary.gain_mono _ (c.an i hi))
    (fun i hi => Elementary.residual_mono _ (c.an i hi) (ha i hi))
    Elementary.Y Elementary.Y_zero.ge Elementary.Y_one.le
  exact fun i hi => Elementary.step _ _ _ (c.qn i hi) (c.qr i hi) (c.an i hi) (c.cap i hi)


/-- A per-label accounting of a list of updates before knowing whether
the final distribution covers anything. There may be several operations at
one stage, aggregated in each of the two expenditures. -/
structure Spend {L : Type} [Fintype L] (n : ℕ) (D : ℕ → Law L)
    (x : L → ℝ) (g μ : ℝ) where
  joint : ℕ → L → ℝ
  repairs : ℕ → L → ℝ
  start : D 0 = Law.empty L
  spent : ∀ i < n, ∀ l, (D (i+1)).marg l - (D i).marg l ≤ joint i l + repairs i l
  share : ∀ l, ∑ i ∈ range n, joint i l ≤ g * x l
  split : ∀ l, ∑ i ∈ range n, repairs i l ≤ 2 * μ * x l

variable {E L : Type} [Fintype L] {path : L → Finset E} {x : L → ℝ}
  {D : ℕ → Law L} {g μ : ℝ}

theorem Spend.marginal (s : Spend n D x g μ) (l : L) :
    (D n).marg l ≤ (g+2*μ) * x l := by
  have h := sum_le_sum (s := range n)
    (fun i hi => s.spent i (mem_range.mp hi) l)
  rw [sum_range_sub (fun i => (D i).marg l), s.start, Law.zero_marg, sub_zero,
    sum_add_distrib] at h
  rw [add_mul]
  exact h.trans (add_le_add (s.share l) (s.split l))

theorem Spend.finish (s : Spend n D x g μ) (he : ∀ e, (D n).miss path e ≤ 0) :
    Rounding path x (g+2*μ) :=
  ⟨D n,(D n).everywhere he,s.marginal⟩

/-- Converts per-edge progress and charges into a genuine law on integral
covers. The construction of stages is a separate premise. -/
theorem elementary_of_stages (s : Spend n D x 0.606 0.646)
    (hedge : ∀ e, ∃ (c : Counts n) (B : ℕ → ℝ),
      Progress c (fun i => (D i).miss path e) 0.646 0.05
        (fun _ q => 0.05*q) (fun _ a z => a*Elementary.W z) B) :
    Rounding path x 1.898 := by
  rw [← Elementary.factor]
  apply s.finish
  intro e
  obtain ⟨c,B,he⟩ := hedge e
  exact elementary_deficit c _ B ((D 0).miss_le_one path e) he

#print axioms criterion
#print axioms Spend.finish
#print axioms elementary_of_stages
end WTAP
