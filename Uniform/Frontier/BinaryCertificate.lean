module

public import Uniform.Frontier.BinaryBonus
public import Uniform.Frontier.BinaryMono
public import Uniform.Frontier.BinaryHeader
public import Uniform.Frontier.BinaryInterpolation

@[expose] public section


/-! # The real scalar theorem from the checks on each block -/
namespace WTAP.BinaryEnvelope
open Price (Bonus)
noncomputable section

theorem scale_le {a b : ℤ} (C : ℕ) (h : a ≤ b) :
    (a:ℝ)/C ≤ (b:ℝ)/C :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem scale_sum {a b k : ℤ} (C : ℕ) (h : a+b ≤ k) :
    (a:ℝ)/C + (b:ℝ)/C ≤ (k:ℝ)/C := by
  rw [← add_div, ← Int.cast_add]
  exact scale_le C h

theorem block_cover (l w B : ℕ) (hB : 0 < B) (x : ℝ)
    (hx : (l:ℝ) ≤ x) (hx' : x ≤ (↑(l+B*w) : ℝ)) :
    ∃ b : ℕ, b < B ∧ (↑(l+b*w) : ℝ) ≤ x ∧ x ≤ (↑(l+b*w+w) : ℝ) := by
  induction B with
  | zero => omega
  | succ B ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at hx'
    rcases le_or_gt (↑(l+B*w) : ℝ) x with h | h
    · exact ⟨B, Nat.lt_succ_self _, h, hx'⟩
    have hp : 0 < B := by
      by_contra! hB'
      rw [show B = 0 by omega, zero_mul, add_zero] at h
      exact h.not_ge hx
    obtain ⟨b,hb,hb',hb''⟩ := ih hp h.le
    exact ⟨b,by omega,hb',hb''⟩

namespace Sliced
theorem domain {g μ l l' : ℝ} {Y : ℝ → ℝ → ℝ} {P : ℝ → ℝ} {s : Side g}
    (h : Bonus P l) (d : Diagonal s P Y μ l) (hl : l' ≤ l) :
    Bonus P l' ∧ Diagonal s P Y μ l' := by
  exact ⟨⟨h.zero, fun q hq hq' => h.nonneg _ hq (hq'.trans hl),
    fun q r hq hr ht => h.super _ _ hq hr (ht.trans hl)⟩,
    fun q r a hq hq' => d q r a hq (hq'.trans hl)⟩

def Fork (g μ k : ℝ) (Y : ℝ → ℝ → ℝ) (m n : ℝ) : Prop :=
  ∃ s t : Side g, ∃ P Q : ℝ → ℝ, Bonus P m ∧ Bonus Q n ∧ P m + Q n ≤ k ∧
    Compatible s t ∧ Diagonal s P Y μ m ∧ Diagonal t Q Y μ n

theorem pad {g μ k : ℝ} {Y : ℝ → ℝ → ℝ}
    (h : ∀ z ∈ Set.Icc (1/2:ℝ) 1, Fork g μ k Y z (1-z))
    (m n : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ n) (hs : m+n ≤ 1) :
    Fork g μ k Y m n := by
  have large (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hle : v ≤ u) (ht : u+v ≤ 1) :
      Fork g μ k Y u v := by
    obtain ⟨s,t,P,Q,hP,hQ,hb,hc,hd,he⟩ :=
      h (1-v) ⟨by linarith only [hle,ht],sub_le_self _ hv⟩
    rw [sub_sub_cancel] at hQ hb he
    have hz : u ≤ 1-v := by linarith only [ht]
    have h' := domain hP hd hz
    exact ⟨s,t,P,Q,h'.1,hQ,(add_le_add (hP.mono hu hz le_rfl) le_rfl).trans hb,hc,h'.2,he⟩
  rcases le_total n m with hle | hle
  · exact large m n hm hn hle hs
  obtain ⟨s,t,P,Q,hP,hQ,hb,hc,hd,he⟩ := large n m hn hm hle (by rwa [add_comm])
  exact ⟨t,s,Q,P,hQ,hP,(add_comm _ _).le.trans hb,hc.symm,he,hd⟩

end Sliced

namespace Data
variable (d : Data)

theorem envelope (hW : 0 < d.W) {b : ℕ} {j : Bool}
    (h : d.sideChecks b j) :
    ∃ s : Side ((d.g:ℝ)/d.C), s.W = interpolate d.W d.C (d.env b j) := by
  obtain ⟨_,_,_,hz,he,hm,_⟩ := h
  refine ⟨⟨interpolate d.W d.C (d.env b j),interp_mono hW
    (fun i hi => scale_le d.C (hm ⟨i,hi⟩)),?_,?_⟩,rfl⟩
  · rw [interpolate,Grid.interpolant_zero hW]
    change (raw (d.env b j) 0 : ℝ)/d.C = 0
    rw [hz,Int.cast_zero,zero_div]
  · rw [interpolate,Grid.interpolant_one hW]
    exact scale_le d.C he

theorem payment (hM : 0 < d.M) {b : ℕ} {j : Bool}
    (h : d.sideChecks b j) :
    Bonus (interpolate d.M d.C (d.pay b j)) ((d.cap b j : ℝ)/d.M) := by
  obtain ⟨hh,_,_,_,_,_,hz,hn,hs⟩ := h
  refine interp_bonus hM hh ?_ ?_ ?_
  · change (raw (d.pay b j) 0 : ℝ)/d.C = 0
    rw [hz,Int.cast_zero,zero_div]
  · intro i hi
    have hp : (0:ℤ) ≤ raw (d.pay b j) i := hn ⟨i,Nat.lt_succ_of_le hi⟩
    exact div_nonneg (by exact_mod_cast hp) (Nat.cast_nonneg _)
  · intro i l hi
    exact scale_sum d.C (hs ⟨i,by omega⟩ ⟨l,by omega⟩ hi)

private theorem ready (hd : d.header = true) {b : ℕ} {j : Bool}
    (side : d.sideChecks b j) (test : d.grid b j) :
    ∃ s : Side ((d.g:ℝ)/d.C), s.W = interpolate d.W d.C (d.env b j) ∧
      Bonus (interpolate d.M d.C (d.pay b j)) ((d.cap b j : ℝ)/d.M) ∧
      Diagonal s (interpolate d.M d.C (d.pay b j)) (interpolate d.N d.C d.y)
        ((d.μ:ℝ)/d.C) ((d.cap b j : ℝ)/d.M) := by
  obtain ⟨hN,hW,hM,_,_,_,_,_,_,_,_,_,_,hmono,_⟩ := of_decide_eq_true hd
  obtain ⟨s,hs⟩ := d.envelope hW side
  have hP := d.payment hM side
  have hm : AntitoneOn (interpolate d.N d.C d.y) (Set.Icc (0:ℝ) 1) :=
    interp_anti hN (fun i hi => scale_le d.C (hmono ⟨i,hi⟩))
  have hu : ∀ r ∈ Set.Icc (0:ℝ) 1, interpolate d.N d.C d.y r ≤ 1 := by
    intro r hr
    refine (hm ⟨le_rfl,zero_le_one⟩ hr hr.1).trans ?_
    rw [interpolate,Grid.interpolant_zero hN]
    exact d.upper hd _ (Nat.zero_le _)
  refine ⟨s,hs,hP,?_⟩
  intro q r a hq hq' hr ha he
  refine grid_diagonal s (interpolate d.N d.C d.y) (interpolate d.M d.C (d.pay b j)) hN
    (d.lower hd) (fun u hu => hP.nonneg _ hu.1 hu.2) hm hu ?_ ?_ ⟨hq,hq'⟩ hr ha he
  · intro i hi x u hn hh hx
    rw [interp_grid hN _ _ hi.le,interp_grid hN _ _ hi]
    exact interp_cell hN _ _ hi hn hh hx
  · intro i l hil hl u hu hu'
    rw [hs,interp_grid hN _ _ (hil.le.trans hl),interp_grid hN _ _ hl,
      interp_grid hN _ _ (Nat.succ_le_of_lt hil |>.trans hl)]
    exact test i l hil hl u hu hu'

private theorem use_block {Y : ℝ → ℝ → ℝ} (hd : d.header = true) {b : ℕ}
    (h : d.blockChecks b) (test : ∀ j,
      ∃ s : Side ((d.g:ℝ)/d.C), s.W = interpolate d.W d.C (d.env b j) ∧
        Bonus (interpolate d.M d.C (d.pay b j)) ((d.cap b j : ℝ)/d.M) ∧
        Sliced.Diagonal s (interpolate d.M d.C (d.pay b j)) Y
          ((d.μ:ℝ)/d.C) ((d.cap b j : ℝ)/d.M)) (z : ℝ)
    (hl : (d.left b : ℝ) ≤ z*d.M) (hr : z*d.M ≤ (↑(d.left b+d.width) : ℝ)) :
    Sliced.Fork ((d.g:ℝ)/d.C) ((d.μ:ℝ)/d.C) ((d.k:ℝ)/d.C) Y z (1-z) := by
  obtain ⟨_,hW,hM,_⟩ := of_decide_eq_true hd
  obtain ⟨s,hs,hP,hD⟩ := test false
  obtain ⟨t,ht,hQ,hE⟩ := test true
  have hc : d.left b + d.width ≤ d.M := (h.1 false).1
  have hm : (0:ℝ) < d.M := Nat.cast_pos.mpr hM
  have h₁ : z ≤ (d.cap b false : ℝ)/d.M := (le_div_iff₀ hm).mpr hr
  have h₂ : 1-z ≤ (d.cap b true : ℝ)/d.M := by
    apply (le_div_iff₀ hm).mpr
    change (1-z)*d.M ≤ (↑(d.M - d.left b) : ℝ)
    rw [Nat.cast_sub (show d.left b ≤ d.M by omega)]
    linarith only [hl]
  have u := Sliced.domain hP hD h₁
  have v := Sliced.domain hQ hE h₂
  refine ⟨s,t,_,_,u.1,v.1,?_,?_,u.2,v.2⟩
  · exact interp_coupled hM hc
      (fun i l r => scale_sum d.C (h.2.2 ⟨i,by omega⟩ l r)) hl hr
  · intro x hx
    rw [hs,ht]
    refine interp_coupled (l := 0) hW (le_refl d.W)
      (fun i _ r => scale_sum d.C (h.2.1 ⟨i,Nat.lt_succ_of_le r⟩)) ?_ ?_
    · rw [Nat.cast_zero]
      exact mul_nonneg hx.1 (Nat.cast_nonneg _)
    · exact mul_le_of_le_one_left (Nat.cast_nonneg _) hx.2

theorem forks {Y : ℝ → ℝ → ℝ} (hd : d.header = true)
    (test : ∀ b : ℕ, b < d.B → ∀ j,
      ∃ s : Side ((d.g:ℝ)/d.C), s.W = interpolate d.W d.C (d.env b j) ∧
        Bonus (interpolate d.M d.C (d.pay b j)) ((d.cap b j : ℝ)/d.M) ∧
        Sliced.Diagonal s (interpolate d.M d.C (d.pay b j)) Y
          ((d.μ:ℝ)/d.C) ((d.cap b j : ℝ)/d.M)) :
    ∀ m n : ℝ, 0 ≤ m → 0 ≤ n → m+n ≤ 1 →
      Sliced.Fork ((d.g:ℝ)/d.C) ((d.μ:ℝ)/d.C) ((d.k:ℝ)/d.C) Y m n := by
  obtain ⟨_,_,_,_,hB,heven,hspan,_,_,_,_,_,_,_,_,hblocks⟩ := of_decide_eq_true hd
  apply Sliced.pad
  intro z hz'
  have h₁ : (↑(d.M/2) : ℝ) ≤ z*d.M := by
    have even : (d.M:ℝ) = 2*(↑(d.M/2) : ℝ) := by exact_mod_cast heven
    linarith only [even,mul_le_mul_of_nonneg_right hz'.1 (Nat.cast_nonneg (α := ℝ) d.M)]
  have h₂ : z*d.M ≤ (↑(d.M/2 + d.B*d.width) : ℝ) := by
    rw [hspan]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hz'.2
  obtain ⟨b,hb,hl,hr⟩ := block_cover _ _ _ hB _ h₁ h₂
  exact d.use_block hd (hblocks ⟨b,hb⟩) (test b hb) z hl hr

/-- All checks concern the numerical arrays. The envelopes and bonuses
are chosen for arbitrary real branch masses with sum at most one. -/
theorem certificate (hd : d.header = true) (check : ∀ b : ℕ, b < d.B → ∀ j : Bool, d.grid b j) :
    Certificate ((d.g:ℝ)/d.C) ((d.μ:ℝ)/d.C) ((d.k:ℝ)/d.C) (interpolate d.N d.C d.y) := by
  obtain ⟨hN,_,_,hC,_,_,_,hg,_,hk,_,hz,hf,hmono,_,hblocks⟩ :=
    of_decide_eq_true hd
  have hm : AntitoneOn (interpolate d.N d.C d.y) (Set.Icc (0:ℝ) 1) :=
    interp_anti hN (fun i hi => scale_le d.C (hmono ⟨i,hi⟩))
  have start : interpolate d.N d.C d.y 0 = 1 := by
    rw [interpolate,Grid.interpolant_zero hN]
    change (raw d.y 0 : ℝ)/d.C = 1
    rw [hz, Int.cast_natCast, div_self (Nat.cast_pos.mpr hC : (0:ℝ) < d.C).ne']
  refine ⟨div_nonneg (by exact_mod_cast hg) (Nat.cast_nonneg _),d.lower hd,
    div_nonneg (by exact_mod_cast hk) (Nat.cast_nonneg _),interp_cont hN _ _,
    fun r hr => (hm ⟨le_rfl,zero_le_one⟩ hr hr.1).trans_eq start,start,?_,?_⟩
  · rw [interpolate,Grid.interpolant_one hN, ← sub_div, ← Int.cast_sub]
    exact scale_le d.C hf
  · exact d.forks (Y := fun r _ => interpolate d.N d.C d.y r) hd
      (fun b hb j => d.ready hd ((hblocks ⟨b,hb⟩).1 j) (check b hb j))

#print axioms certificate
end Data
end
end WTAP.BinaryEnvelope
