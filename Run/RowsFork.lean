module

public import Run.RowsTable
public import Run.RowsMesh
public import Uniform.Frontier.StrongLP

@[expose] public section

/-! Choose a largest outgoing activation mass, breaking ties in edge order.
The selected mass is padded to at least one half before locating a bin.
The opposite side can only decrease relative to the remaining quota. -/
namespace WTAP.Frontier.RowCalc
open WTAP.Time ScheduleData Trimming Turing.MultiTapeTM ComputableInPolyTime
open BinaryEnvelope Finset

abbrev Key := ℕ × Bool
abbrev keyEnc := encProd encUnary encBool

def scaled (D x : ℕ) := if decide (D < 2*x) then 2*x else D

def covers (t : Slices) (D x b : ℕ) :=
  decide (t.base.left b * (2*D) ≤ scaled D x * t.base.M) &&
    decide (scaled D x * t.base.M ≤ (t.base.left b + t.base.width) * (2*D))

def bin (t : Slices) (D x : ℕ) :=
  Selection.first t.base.B (covers t D x) 0

def best (x : Context) (i e : ℕ) :=
  decide (source x.1 e = i) && (List.range (edges x.1)).all fun f =>
    decide (Selection.load x i f ≤ Selection.load x i e)

def leader (x : Context) (i : ℕ) := Selection.first (edges x.1) (best x i) 0

def fork (t : Slices) (x : Context) (i e : ℕ) : Key :=
  let j := leader x i
  (bin t x.2.1 (Selection.load x i j), decide (e ≠ j))

def fallback (t : Slices) : Key := (bin t 1 1,false)

def resolve (t : Slices) (x : Context) (i e : ℕ) :=
  if decide (source x.1 e = i) then fork t x i e else fallback t

def route (t : Slices) (x : Context) (i e : ℕ) :=
  resolve t x i ((Selection.step x i)^[vertices x - 1] e)

section Cost
variable {γ : Type} {src : γ ↪ Tape} {d q i e : γ → ℕ} {x : γ → Context}

theorem bin_time (t : Slices) (hd : ComputableInPolyTime d src encNat)
    (hq : ComputableInPolyTime q src encNat) :
    ComputableInPolyTime (fun z => bin t (d z) (q z)) src encUnary := by
  have p := fst src encUnary
  have a := hd.comp p
  have b := binary_mul' (const 2) (hq.comp p)
  have w := binary_mul' ((binary_lt' a b).ite b a) (const t.base.M)
  have l := binary_add' (const (t.base.M/2))
    (binary_mul' (unary_to_binary.comp (snd src encUnary)) (const t.base.width))
  have D := binary_mul' (const 2) a
  exact Selection.first_time (f := fun z => covers t (d z) (q z)) (const t.base.B) (const 0)
    (bool_and.comp ((binary_le' (binary_mul' l D) w).prod
      (binary_le' w (binary_mul' (binary_add' l (const t.base.width)) D))))

variable (hx : ComputableInPolyTime x src contextEnc) (hi : ComputableInPolyTime i src encUnary)
    (he : ComputableInPolyTime e src encUnary)
include hx hi
theorem leader_time : ComputableInPolyTime (fun z => leader (x z) (i z)) src encUnary := by
  have p := fst src encUnary
  have x' := hx.comp p
  have i' := hi.comp p
  have e' := snd src encUnary
  have q := fst (encProd src encUnary) encUnary
  have le := binary_le' (Selection.load_time (x'.comp q) (i'.comp q) (snd _ _))
    ((Selection.load_time x' i' e').comp q)
  have h := allWithInput (test := fun z : γ × ℕ => fun f =>
    decide (Selection.load (x z.1) (i z.1) f ≤ Selection.load (x z.1) (i z.1) z.2))
    (range.comp (edges_time x'.fst')) le
  exact Selection.first_time (f := fun z => best (x z) (i z)) (edges_time hx.fst') (const 0)
    (bool_and.comp (((Selection.arc_time x' e').fst'.decide_eq' i').prod h))

include he in
theorem route_time (t : Slices) :
    ComputableInPolyTime (fun z => route t (x z) (i z) (e z)) src keyEnc := by
  have n := unary_sub.comp ((vertices_time.comp hx).prod (const 1))
  have a := Selection.walk_time hx hi he n
  have j := leader_time hx hi
  have b := bin_time t hx.snd'.fst' (Selection.load_time hx hi j)
  have neq : ComputableInPolyTime (fun z => decide (((Selection.step (x z) (i z))^[
      vertices (x z)-1] (e z)) ≠ leader (x z) (i z))) src encBool := by
    apply (bool_not.comp (a.decide_eq' j)).of_enc_eq
    intro z
    simp [Function.comp_apply,_root_.decide_not]
  exact ((Selection.arc_time hx a).fst'.decide_eq' hi).ite (b.prod neq) (const (fallback t))
end Cost

theorem first_hit {n : ℕ} {p : ℕ → Bool} (h : ∃ i < n, p i = true) :
    Selection.first n p 0 < n ∧ p (Selection.first n p 0) = true := by
  obtain ⟨i,hi,hp⟩ := h
  have hs : ((List.range n).find? p).isSome :=
    List.find?_isSome.mpr ⟨i,List.mem_range.mpr hi,hp⟩
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp hs
  rw [Selection.first,hj,Option.getD_some]
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hj),List.find?_some hj⟩

theorem bin_spec {t : Slices} (h : Checked t) {D x : ℕ} (hD : 0 < D)
    {r : ℝ} (hr : r ≤ 1) (hx : (D:ℝ)*r = x) :
    Fits t (bin t D x) (max (1/2) r) := by
  have hd : (0:ℝ) < D := Nat.cast_pos.mpr hD
  let z := max (1/2) r
  have hhi : z ≤ 1 := max_le (by norm_num) hr
  have hlo : (1:ℝ)/2 ≤ z := le_max_left _ _
  have hs : (scaled D x:ℝ) = (2*D)*z := by
    have hh : D < 2*x ↔ (1:ℝ)/2 < r := by
      have hh' : D < 2*x ↔ (D:ℝ) < 2*x := by norm_cast
      rw [hh',← hx,← mul_assoc,mul_comm (2:ℝ) (D:ℝ),mul_assoc]
      have h' : (D:ℝ) < D*(2*r) ↔ 1 < 2*r := by
        simpa using (show (D:ℝ)*1 < D*(2*r) ↔ 1 < 2*r from mul_lt_mul_iff_right₀ hd)
      rw [h']
      constructor <;> intro ha <;> linarith
    simp only [scaled,decide_eq_true_eq,hh,z]
    split
    · next hu => rw [max_eq_right hu.le]; push_cast; rw [← hx,mul_assoc]
    · next hu => rw [max_eq_left (le_of_not_gt hu)]; ring
  have eq (b : ℕ) : covers t D x b = true ↔
      (t.base.left b : ℝ) ≤ z*t.base.M ∧
        z*t.base.M ≤ (↑(t.base.left b + t.base.width) : ℝ) := by
    have e : covers t D x b = true ↔
        (t.base.left b : ℝ) * (2*D) ≤ (scaled D x:ℝ)*t.base.M ∧
          (scaled D x:ℝ)*t.base.M ≤ (↑(t.base.left b + t.base.width) : ℝ)*(2*D) := by
      rw [covers,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
      norm_cast
    have pos : (0:ℝ) < 2*D := by positivity
    rw [e,hs,mul_assoc (2*(D:ℝ)) z,mul_comm _ (2*(D:ℝ)),mul_comm _ (2*(D:ℝ)),
      mul_le_mul_iff_right₀ pos,mul_le_mul_iff_right₀ pos]
  obtain ⟨_,_,_,_,hB,heven,hspan,_⟩ := h.ok.head
  change 0 < t.base.B at hB
  have h₁ : (↑(t.base.M/2) : ℝ) ≤ z*t.base.M := by
    have even : (t.base.M:ℝ) = 2*(↑(t.base.M/2) : ℝ) := by exact_mod_cast heven
    linarith only [even,mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg (α := ℝ) t.base.M)]
  have h₂ : z*t.base.M ≤ (↑(t.base.M/2 + t.base.B*t.base.width) : ℝ) := by
    change t.base.M/2 + t.base.B*t.base.width = t.base.M at hspan
    rw [hspan]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hhi
  obtain ⟨b,hb,hl,hr'⟩ := block_cover _ _ _ hB _ h₁ h₂
  obtain ⟨hv,hu⟩ := first_hit (n := t.base.B) (p := covers t D x)
    ⟨b,hb,(eq b).mpr ⟨hl,hr'⟩⟩
  exact ⟨hv,((eq _).mp hu).1,((eq _).mp hu).2⟩

theorem fallback_spec {t : Slices} (h : Checked t) :
    Fits t (fallback t).1 1 := by
  have hh := bin_spec (D := 1) (x := 1) h (by decide) (r := 1) le_rfl (by simp)
  rwa [max_eq_right (by norm_num : (1:ℝ)/2 ≤ 1)] at hh

end WTAP.Frontier.RowCalc
