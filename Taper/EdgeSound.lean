module

public import Taper.Spec
public import Taper.PaySound

@[expose] public section

/-!
# From cell certificates to an entire edge

The test rounds up the threshold and rounds down the bonus and the rate
at each clipped endpoint. Interpolating these inequalities works even
when a cell ends at the edge's upper endpoint.
-/

noncomputable section
namespace WTAP.Taper

private theorem mix_bounds {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    mix t a b ∈ Set.Icc a b := by
  unfold mix
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hab ht.1],
    by linarith only [mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr ht.2)]⟩

private theorem mix_exists {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, mix t a b = x := by
  have hc : Continuous (fun t => mix t a b) :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  exact intermediate_value_Icc zero_le_one hc.continuousOn
    (show x ∈ Set.Icc (mix 0 a b) (mix 1 a b) by simp [mix,ha,hb])

private theorem mix_mono {t a b p q : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ha : a ≤ p) (hb : b ≤ q) : mix t a b ≤ mix t p q :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hb ht.1)

private def line (l h p q C x : ℝ) : ℝ := ((h-x)*p+(x-l)*q)/(h-l)/C

private theorem line_mix {a b l h t u : ℝ} (p q C : ℝ) (hl : l < h)
    (he : mix t a b = mix u l h) :
    mix t (line l h p q C a) (line l h p q C b) = mix u (p/C) (q/C) := by
  calc
    _ = line l h p q C (mix t a b) := by unfold mix line; ring
    _ = mix u (p/C) (q/C) := by
      rw [he,line,show (h-mix u l h)*p+(mix u l h-l)*q = mix u p q*(h-l) by
        unfold mix; ring, mul_div_cancel_right₀ _ (sub_pos.mpr hl).ne']
      unfold mix
      ring

private theorem rounded {m n : Nat} (hn : 0 < n) :
    ((m/n : Nat) : ℝ) ≤ (m : ℝ)/n ∧ (m : ℝ)/n ≤ (((m+(n-1))/n : Nat) : ℝ) := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨(le_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr ?_⟩
  · exact_mod_cast Nat.div_mul_le_self m n
  · have h := Nat.lt_mul_div_succ (m+(n-1)) hn
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm n] at h
    have hu : m ≤ (m+(n-1))/n*n := by omega
    exact_mod_cast hu

private theorem rounded_line {l h C x : Nat} (p q : Nat) (hc : 0 < C) (hl : l < h)
    (ha : l ≤ x) (hb : x ≤ h) :
    ((blend l h p q x/(h-l) : Nat) : ℝ)/C ≤ line l h p q C x ∧
    line l h p q C x ≤ (((blend l h p q x+(h-l-1))/(h-l) : Nat) : ℝ)/C := by
  have eq : line l h p q C x = ((blend l h p q x : Nat) : ℝ)/(↑(h-l : Nat) : ℝ)/C := by
    simp only [line,blend,Nat.cast_add,Nat.cast_mul,Nat.cast_sub ha,Nat.cast_sub hb,
      Nat.cast_sub hl.le]
  rw [eq]
  have hdiv := rounded (m:=blend l h p q x) (Nat.sub_pos_of_lt hl)
  have hc' : (0:ℝ) ≤ C := (Nat.cast_pos.mpr hc).le
  exact ⟨div_le_div_of_nonneg_right hdiv.1 hc',div_le_div_of_nonneg_right hdiv.2 hc'⟩

private theorem round_mix {l h C a b : Nat} {t u : ℝ} (p q : Nat) (hc : 0 < C)
    (hl : l < h) (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ h)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (he : mix t a b = mix u l h) :
    mix t (((blend l h p q a/(h-l) : Nat) : ℝ)/C)
      (((blend l h p q b/(h-l) : Nat) : ℝ)/C) ≤ mix u (p/C) (q/C) ∧
    mix u (p/C) (q/C) ≤ mix t ((((blend l h p q a+(h-l-1))/(h-l) : Nat) : ℝ)/C)
      ((((blend l h p q b+(h-l-1))/(h-l) : Nat) : ℝ)/C) := by
  have ha' := rounded_line p q hc hl ha (hab.trans hb)
  have hb' := rounded_line p q hc hl (ha.trans hab) hb
  rw [← line_mix p q C (Nat.cast_lt.mpr hl) he]
  exact ⟨mix_mono ht ha'.1 hb'.1,mix_mono ht ha'.2 hb'.2⟩

private theorem tick_lt_next {d : Params} (hd : Base d) (j : Nat) :
    tick d j < tick d (j+1) := by
  cases j with
  | zero =>
    have h := Nat.mul_pos (Nat.mul_pos hd.hμ hd.hm) hd.hw
    simpa [tick,shift] using h
  | succ j =>
    simp only [tick,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    exact Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self j) hd.hc)
        hd.hm) _

/-- Prefer the cell on the left at a tick, except at the initial point
of the edge. In particular this covers the last tick of the grid. -/
private theorem choose_cell {d : Params} {e : Edge} {x : ℝ} (he : e.l < e.h)
    (hh : e.h ≤ tick d (d.W+1)) (hx : x ∈ Set.Icc (e.l : ℝ) e.h) :
    ∃ j, j ≤ d.W ∧ tick d j < e.h ∧ e.l < tick d (j+1) ∧
      (tick d j : ℝ) ≤ x ∧ x ≤ tick d (j+1) := by
  classical
  let P (j : Nat) := x ≤ tick d (j+1) ∧ e.l < tick d (j+1)
  have hw : P d.W := ⟨hx.2.trans (Nat.cast_le.mpr hh),he.trans_le hh⟩
  have h : ∃ j, P j := ⟨d.W,hw⟩
  let j := Nat.find h
  have hj : P j := Nat.find_spec h
  suffices hh' : tick d j < e.h ∧ (tick d j : ℝ) ≤ x from
    ⟨j,Nat.find_min' h hw,hh'.1,hj.2,hh'.2,hj.1⟩
  by_cases hz : j = 0
  · rw [hz,show tick d 0 = 0 by rfl,Nat.cast_zero]
    exact ⟨(Nat.zero_le _).trans_lt he,(Nat.cast_nonneg _).trans hx.1⟩
  have hm : ¬ P (j-1) := Nat.find_min h (show j-1 < j by omega)
  unfold P at hm
  rw [show j-1+1 = j by omega] at hm
  rcases le_or_gt (tick d j) e.l with hle|hlt
  · exact ⟨hle.trans_lt he,(Nat.cast_le.mpr hle).trans hx.1⟩
  · have hs : (tick d j : ℝ) < x := lt_of_not_ge (fun h => hm ⟨h,hlt⟩)
    exact ⟨Nat.cast_lt.mp (hs.trans_le hx.2),hs.le⟩

private theorem pay_sound {d : Params} {w j a b : Nat} {t : ℝ} (hd : Base d)
    (hw : knot w 0 = 0) (hj : j ≤ d.W) (ha : tick d j ≤ a) (hab : a ≤ b)
    (hb : b ≤ tick d (j+1)) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    mix t (pay d w j a/d.C) (pay d w j b/d.C) ≤ env d w (arg d (mix t a b)) := by
  have hx := mix_bounds (Nat.cast_le.mpr hab) ht
  obtain ⟨u,hu,he⟩ := mix_exists ((Nat.cast_le.mpr ha).trans hx.1) (hx.2.trans (Nat.cast_le.mpr hb))
  rw [← he,env_eq_mix hd hw hj hu]
  exact (round_mix (wage w j) (wage w (j+1)) hd.hc (tick_lt_next hd j) ha hab hb ht he.symm).1

theorem edge_sound {d : Params} {e : Edge} {w y : Nat} (hd : Base d)
    (he : e.l < e.h) (hh : e.h ≤ tick d (d.W+1)) (hw : knot w 0 = 0)
    (h : ∀ j, j ≤ d.W → tick d j < e.h → e.l < tick d (j+1) →
      CellOK d y w e j (max e.l (tick d j)) (min e.h (tick d (j+1)))) :
    EdgeOK d y w e := by
  intro t ht
  have hx := mix_bounds (Nat.cast_le.mpr he.le) ht
  obtain ⟨j,hj,hjl,hjh,hlo,hhi⟩ := choose_cell he hh hx
  let a := max e.l (tick d j)
  let b := min e.h (tick d (j+1))
  have ha : (a : ℝ) ≤ mix t e.l e.h := by
    unfold a
    rw [Nat.cast_max]
    exact max_le hx.1 hlo
  have hb : mix t e.l e.h ≤ (b : ℝ) := by
    unfold b
    rw [Nat.cast_min]
    exact le_min hx.2 hhi
  have hab : a ≤ b := Nat.cast_le.mp (ha.trans hb)
  obtain ⟨u,hu,hu'⟩ := mix_exists ha hb
  have hs := (round_mix e.s e.z hd.hc he (le_max_left _ _) hab (min_le_left _ _) hu hu').2
  have hp := (round_mix e.p e.q hd.hc he (le_max_left _ _) hab (min_le_left _ _) hu hu').1
  have hv := pay_sound hd hw hj (le_max_right _ _) hab (min_le_right _ _) hu
  rw [hu'] at hv
  exact (((h j hj hjl hjh u hu).monoS hs).monoP hp).monoV hv

end WTAP.Taper
end

#print axioms WTAP.Taper.edge_sound
