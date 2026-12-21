module

public import Uniform.Frontier.BinaryFork

@[expose] public section


/-! # A necessary bonus for the binary fork certificates

Compare the potential at equal birth and activation masses to the
line 1 − r. Truncating the difference above at zero lets us add the
two envelope tests at complementary masses and telescope on a grid.
The proof needs no continuity in the activation coordinate.
-/
noncomputable section
namespace WTAP.BinaryEnvelope

variable {g μ k : ℝ}

/-- The two sums of forward differences have the same endpoints,
since the second one runs through the interior mesh in reverse. -/
private theorem reflected_sum (H : ℝ → ℝ) {a c : ℝ} (ha : 0 < a) {n : ℕ}
    (hn : 0 < n) (he : (n : ℝ)*a = 1)
    (pair : ∀ r : ℝ, a ≤ r → r+a ≤ 1 →
      c ≤ H (r+a) - H r + (H (1-r+a) - H (1-r))) :
    ((n:ℝ)-1)*c ≤ 2 * (H 1 - H a) := by
  let D (x : ℝ) := H x - H (1-x+a)
  have aux (i : ℕ) (hi : i < n) : (i:ℝ)*c ≤ D (a+i*a) - D a := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h : (i:ℝ)+2 ≤ n := by exact_mod_cast hi
      have hr : a+i*a+a ≤ 1 := by
        linarith only [mul_le_mul_of_nonneg_right h ha.le,he]
      have hstep := pair (a+i*a)
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) ha.le)) hr
      have hprev := ih (by omega)
      rw [Nat.cast_succ, show a+((i:ℝ)+1)*a = a+i*a+a by ring]
      unfold D at hprev ⊢
      rw [show 1-(a+i*a+a)+a = 1-(a+i*a) by ring]
      linarith only [hstep,hprev]
  have h := aux (n-1) (by omega)
  rw [Nat.cast_sub hn, Nat.cast_one, show a+((n:ℝ)-1)*a = 1 by linarith only [he]] at h
  unfold D at h
  rw [sub_self,zero_add,sub_add_cancel] at h
  linarith only [h]

/-- A scalar obstruction from the initial step, the terminal budget
and the reflected increment inequalities alone. -/
theorem clipped_bound (H : ℝ → ℝ)
    (start : ∀ a : ℝ, 0 < a → a ≤ 1 → a*(1-μ-g) ≤ H a)
    (finish : H 1 ≤ -k)
    (pair : ∀ r a : ℝ, 0 < a → a ≤ r → r+a ≤ 1 →
      a*(2-(g+2*μ))-k ≤ H (r+a) - H r + (H (1-r+a) - H (1-r)))
    (n : ℕ) (hn : 0 < n) :
    2 - (g + 2*μ) ≤ g/n + ((n:ℝ)-3)*k := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let a := 1/(n:ℝ)
  have ha : 0 < a := one_div_pos.mpr hn'
  have he : (n:ℝ)*a = 1 := mul_one_div_cancel hn'.ne'
  have hi : a ≤ 1 := by
    have hu : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_right hu ha.le,he]
  have hs := reflected_sum H ha hn he (pair · a ha)
  have htotal : ((n:ℝ)-1)*(a*(2-(g+2*μ))-k) =
      (2-(g+2*μ)) - a*(2-(g+2*μ)) - ((n:ℝ)-1)*k := by
    linarith only [congrArg (fun x => x*(2-(g+2*μ))) he]
  rw [htotal] at hs
  rw [show g/(n:ℝ) = g*a by unfold a; ring]
  linarith only [hs,start a ha hi,finish]

namespace Sliced
open WTAP.Price (Bonus)
variable {Y : ℝ → ℝ → ℝ}

private def excess (Y : ℝ → ℝ → ℝ) (μ r : ℝ) := Y r r - μ*r - (1-r)
private def clipped (Y : ℝ → ℝ → ℝ) (μ r : ℝ) := min (excess Y μ r) 0

private theorem terminal (H : Certificate g μ k Y) : excess Y μ 1 ≤ -k := by
  unfold excess
  linarith only [H.finish]

private theorem drift (H : Certificate g μ k Y) {s : Side g} {P : ℝ → ℝ} {r a : ℝ}
    (hP : Bonus P r) (hd : Diagonal s P Y μ r)
    (hr : 0 ≤ r) (ha : 0 < a) (he : r+a ≤ 1) :
    clipped Y μ r + a*(1-μ-s.W (1-r)) - P r ≤ excess Y μ (r+a) := by
  have hr' : r ≤ r+a := le_add_of_nonneg_right ha.le
  have hr1 : r ∈ Set.Icc (0:ℝ) 1 := ⟨hr,hr'.trans he⟩
  have hp := hP.nonneg _ hr le_rfl
  have hx := diagonal s (fun z => Y z r) H.hμ hp hr
    (H.cont _ hr1) (H.upper _ hr1) (fun u b => hd r u b hr le_rfl)
    le_rfl ha he (1-r) ⟨sub_nonneg.mpr hr1.2,sub_le_self _ hr⟩
  have hn := hr.trans hr'
  have hm : Y (r+a) r ≤ Y (r+a) (r+a) :=
    H.mono _ ⟨hn,he⟩ ⟨hr,hr'⟩ ⟨hn,le_rfl⟩ hr'
  have hmax := min_add_max (excess Y μ r) 0
  unfold drop at hx
  unfold clipped excess at *
  linarith only [hx,hm,hmax,min_le_right (μ*a) (P r)]

/-- Applying the same test to a batch that ends at 1 bounds the
affine lower estimate by zero throughout the remaining interval. -/
private theorem clipped_drift (H : Certificate g μ k Y) {s : Side g} {P : ℝ → ℝ} {r a : ℝ}
    (hP : Bonus P r) (hd : Diagonal s P Y μ r)
    (hr : 0 ≤ r) (ha : 0 < a) (he : r+a ≤ 1) :
    clipped Y μ r + a*(1-μ-s.W (1-r)) - P r ≤ clipped Y μ (r+a) := by
  refine le_min (drift H hP hd hr ha he) ?_
  rcases le_total (1-μ-s.W (1-r)) 0 with h|h
  · have hh : clipped Y μ r ≤ 0 := min_le_right _ _
    linarith only [hh,mul_nonpos_of_nonneg_of_nonpos ha.le h,hP.nonneg _ hr le_rfl]
  · have ht := drift H hP hd hr (show 0 < 1-r by linarith) (by linarith)
    rw [add_sub_cancel] at ht
    have hs := mul_le_mul_of_nonneg_right (show a ≤ 1-r by linarith) h
    linarith only [ht,hs,terminal H,H.hk]

private theorem initial (H : Certificate g μ k Y) (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
    a*(1-μ-g) ≤ clipped Y μ a := by
  obtain ⟨s,_,P,_,hP,_,_,_,hd,_⟩ := H.fork 0 0 le_rfl le_rfl (by norm_num)
  have hi := clipped_drift H hP hd le_rfl ha (by simpa)
  have hz : clipped Y μ 0 = 0 := by simp [clipped,excess,H.start]
  rw [hz,sub_zero,hP.zero,zero_add,zero_add,sub_zero] at hi
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left s.cap _) ha.le).trans hi

private theorem reflected (H : Certificate g μ k Y) (r a : ℝ) (ha : 0 < a)
    (hr : a ≤ r) (he : r+a ≤ 1) :
    a*(2-(g+2*μ))-k ≤ clipped Y μ (r+a) - clipped Y μ r +
      (clipped Y μ (1-r+a) - clipped Y μ (1-r)) := by
  have h0 := ha.le.trans hr
  have h1 : 0 ≤ 1-r := by linarith
  obtain ⟨s,t,P,Q,hP,hQ,hb,hc,hd,hf⟩ := H.fork r (1-r) h0 h1 (by linarith)
  have hl := clipped_drift H hP hd h0 ha he
  have hu := clipped_drift H hQ hf h1 ha (by linarith)
  have h := hc (1-r) ⟨h1,sub_le_self _ h0⟩
  linarith only [hl,hu,hb,mul_le_mul_of_nonneg_left h ha.le]

/-- Necessary for any ordered family of activation potentials,
including families with infinitely many distinct rows. -/
theorem Certificate.bonus_bound (H : Certificate g μ k Y) (n : ℕ) (hn : 0 < n) :
    2 - (g + 2*μ) ≤ g/n + ((n:ℝ)-3)*k :=
  clipped_bound (clipped Y μ) (initial H) ((min_le_left _ _).trans (terminal H))
    (reflected H) n hn

theorem Certificate.zero_bonus (H : Certificate g μ 0 Y) : 2 ≤ g + 2*μ := by
  by_contra! h
  have hp : 0 < 2 - (g + 2*μ) := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (g / (2 - (g + 2*μ)))
  have hn' : 0 < (n:ℝ) := (div_nonneg H.hg hp.le).trans_lt hn
  have hb := H.bonus_bound n (Nat.cast_pos.mp hn')
  rw [mul_zero,add_zero] at hb
  have hc := (div_lt_iff₀ hp).mp hn
  linarith only [hc,(le_div_iff₀ hn').mp hb]

end Sliced

variable {Y : ℝ → ℝ}

theorem Certificate.bonus_bound (H : Certificate g μ k Y) (n : ℕ) (hn : 0 < n) :
    2 - (g + 2*μ) ≤ g/n + ((n:ℝ)-3)*k :=
  H.sliced.bonus_bound n hn

theorem Certificate.zero_bonus (H : Certificate g μ 0 Y) : 2 ≤ g + 2*μ :=
  H.sliced.zero_bonus

#print axioms Sliced.Certificate.bonus_bound
#print axioms Sliced.Certificate.zero_bonus
#print axioms Certificate.bonus_bound
#print axioms Certificate.zero_bonus
end WTAP.BinaryEnvelope
end
