module

public import Run.RowsCore
public import Uniform.Frontier.BinaryEval
public import Uniform.Frontier.BinarySlices

@[expose] public section

/-! Exact interpolation on the schedule denominator. The potentially large
quotient of two binary integers is used as an address only after a bounded
scan. This keeps the program polynomial also on malformed inputs. -/
namespace WTAP.Frontier.RowCalc
open WTAP.Time ScheduleData Turing.MultiTapeTM ComputableInPolyTime
open BinaryEnvelope

def wire (v : Array ℤ) := v.toList.map Int.toNat

def address (n a : ℕ) := Selection.first (n+1) (fun i => decide (i = a)) 0

def eval (n : ℕ) (v : List ℕ) (D x : ℕ) :=
  let a := n*x
  let i := address n (a/D)
  let r := a - D*(a/D)
  (D-r)*v.getD i 0 + r*v.getD (i+1) 0

theorem wire_spec (v : Array ℤ) (hv : ∀ i, 0 ≤ raw v i) (i : ℕ) :
    ((wire v).getD i 0 : ℤ) = raw v i := by
  have h := hv i
  simp only [wire,List.getD_eq_getElem?_getD,List.getElem?_map,Array.getElem?_toList,raw] at *
  cases he : v[i]? with
  | none => rfl
  | some a =>
    rw [he] at h
    exact Int.toNat_of_nonneg h

theorem address_spec {n a : ℕ} (h : a ≤ n) : address n a = a := by
  have hs : ((List.range (n+1)).find? fun i => decide (i = a)).isSome :=
    List.find?_isSome.mpr ⟨a,List.mem_range.mpr (Nat.lt_succ_of_le h),by simp⟩
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp hs
  have eq := List.find?_some hi
  rw [decide_eq_true_eq] at eq
  rw [address,Selection.first,hi,Option.getD_some,eq]

theorem eval_exact {n D x : ℕ} (v : Array ℤ) (hv : ∀ i, 0 ≤ raw v i)
    (hD : 0 < D) (hx : x ≤ D) :
    (eval n (wire v) D x : ℤ) = evalNum n v x D := by
  have ha : n*x/D ≤ n := Nat.div_le_of_le_mul ((Nat.mul_le_mul_left n hx).trans_eq (mul_comm n D))
  simp only [eval,address_spec ha,← Nat.mod_eq_sub_mul_div,Int.natCast_add,Int.natCast_mul,
    Int.natCast_sub (Nat.mod_lt (n*x) hD).le,wire_spec v hv]
  simp only [evalNum,← Int.natCast_mul,← Int.natCast_ediv,← Int.natCast_emod,Int.toNat_natCast,raw]

theorem eval_spec {n C D x : ℕ} (v : Array ℤ) (hv : ∀ i, 0 ≤ raw v i)
    (hn : 0 < n) (hC : 0 < C) (hD : 0 < D) {r : ℝ} (hr : r ≤ 1) (hx : (D:ℝ)*r = x) :
    (eval n (wire v) D x : ℝ) = (C:ℝ) * D * interpolate n C v r := by
  have hD' : (0:ℝ) < D := Nat.cast_pos.mpr hD
  have hle : x ≤ D := Nat.cast_le (α := ℝ) |>.mp
    (hx.ge.trans (mul_le_of_le_one_right hD'.le hr))
  rw [← Int.cast_natCast,eval_exact v hv hD hle,
    evalNum_spec v hn hC (by exact_mod_cast hD) (by exact_mod_cast Nat.zero_le x)
      (by exact_mod_cast hle),Int.cast_natCast,Int.cast_natCast,← hx,
    mul_div_cancel_left₀ _ hD'.ne',mul_comm (C:ℝ)]

variable {γ : Type} {src : γ ↪ Tape} {d x : γ → ℕ} {v : γ → List ℕ}

theorem address_time (n : ℕ) (hx : ComputableInPolyTime x src encNat) :
    ComputableInPolyTime (fun z => address n (x z)) src encUnary :=
  Selection.first_time (f := fun z i => decide (i = x z)) (const (n+1)) (const 0)
    ((unary_to_binary.comp (snd src encUnary)).decide_eq' (hx.comp (fst src encUnary)))

theorem eval_time (n : ℕ) (hv : ComputableInPolyTime v src curveEnc)
    (hd : ComputableInPolyTime d src encNat) (hx : ComputableInPolyTime x src encNat) :
    ComputableInPolyTime (fun z => eval n (v z) (d z) (x z)) src encNat := by
  have a := binary_mul' (const n) hx
  have q := binary_div' a hd
  have i := address_time n q
  have r := binary_sub' a (binary_mul' hd q)
  exact binary_add' (binary_mul' (binary_sub' hd r) (listGetDWithInput hv i 0))
    (binary_mul' r (listGetDWithInput hv (unary_add' i (const 1)) 0))

/-- Select the last cut at most the scaled argument, including at ties. -/
def lastCut (t : Slices) (D x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if decide (t.cut n * D ≤ x*t.base.M) then n else lastCut t D x n

theorem lastCut_time (t : Slices) (n : ℕ)
    (hd : ComputableInPolyTime d src encNat) (hx : ComputableInPolyTime x src encNat) :
    ComputableInPolyTime (fun z => lastCut t (d z) (x z) n) src encUnary := by
  induction n with
  | zero => exact const 0
  | succ n ih =>
    exact (binary_le' (binary_mul' (const (t.cut n)) hd)
      (binary_mul' hx (const t.base.M))).ite (const n) ih

theorem lastCut_bound (t : Slices) (D x n : ℕ) :
    (∀ i < n, t.cut i * D ≤ x*t.base.M → i ≤ lastCut t D x n) ∧
    (lastCut t D x n = 0 ∨
      (lastCut t D x n < n ∧ t.cut (lastCut t D x n) * D ≤ x*t.base.M)) := by
  induction n with
  | zero => exact ⟨fun _ h => by omega,Or.inl rfl⟩
  | succ n ih =>
    rw [lastCut]
    by_cases h : t.cut n * D ≤ x*t.base.M
    · rw [ite_eq_left (decide_eq_true h)]
      exact ⟨fun _ hi _ => Nat.le_of_lt_succ hi, Or.inr ⟨Nat.lt_succ_self _,h⟩⟩
    · simp only [decide_eq_true_eq,ite_eq_right h]
      refine ⟨?_,ih.2.imp_right fun u => ⟨Nat.lt_succ_of_lt u.1,u.2⟩⟩
      intro i hi hp
      exact ih.1 i (lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun he => h (he ▸ hp))) hp

open Finset in
theorem lastCut_spec {t : Slices} {test} (ht : t.Valid test) {D x : ℕ}
    (hD : 0 < D) {r : ℝ} (hr : 0 ≤ r) (hx : (D:ℝ)*r = x) :
    lastCut t D x t.y.size = t.index r := by
  have h (i : ℕ) : t.level i ≤ r ↔ t.cut i * D ≤ x*t.base.M := by
    have hD' : (0:ℝ) < D := Nat.cast_pos.mpr hD
    have hM : (0:ℝ) < t.base.M := Nat.cast_pos.mpr ht.head.2.2.1
    rw [Slices.level,div_le_iff₀ hM,← mul_le_mul_iff_right₀ hD',← mul_assoc (D:ℝ) r, hx,
      mul_comm (D:ℝ)]
    norm_cast
  obtain ⟨hu,hl⟩ := lastCut_bound t D x t.y.size
  obtain ⟨hi,hj⟩ := mem_filter.mp (ht.index_mem hr)
  refine le_antisymm ?_ (hu _ (mem_range.mp hi) ((h _).mp hj))
  rcases hl with hz|hh
  · rw [hz]; exact Nat.zero_le _
  · rw [Slices.index,dite_eq_left (ht.nonempty hr)]
    exact le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr hh.1,(h _).mpr hh.2⟩)

def potentials (t : Slices) := List.ofFn fun i : Fin t.y.size => wire (t.row i.val)

def Ynum (t : Slices) (D x r : ℕ) : ℕ :=
  eval t.base.N ((potentials t).getD (lastCut t D x t.y.size) []) D r

theorem Ynum_time (t : Slices) (hd : ComputableInPolyTime d src encNat)
    (hx : ComputableInPolyTime x src encNat)
    {r : γ → ℕ} (hr : ComputableInPolyTime r src encNat) :
    ComputableInPolyTime (fun z => Ynum t (d z) (x z) (r z)) src encNat :=
  eval_time t.base.N (listGetDWithInput (encA := curveEnc) (const (potentials t))
    (lastCut_time t _ hd hx) []) hd hr

theorem Ynum_spec {t : Slices} {test} (ht : t.Valid test)
    (hn : ∀ j < t.y.size, ∀ i, 0 ≤ raw (t.row j) i)
    {D x z : ℕ} (hD : 0 < D) {q r : ℝ} (hq : 0 ≤ q) (hr : r ≤ 1)
    (hx : (D:ℝ)*q = x) (hz : (D:ℝ)*r = z) :
    (Ynum t D x z : ℝ) = (t.base.C:ℝ) * D * t.Y r q := by
  rw [Ynum,lastCut_spec ht hD hq hx,potentials]
  rw [Raw.tab_get (i := ⟨t.index q,ht.index_lt hq⟩)]
  exact eval_spec _ (hn _ (ht.index_lt hq)) ht.head.1 ht.head.2.2.2.1 hD hr hz

end WTAP.Frontier.RowCalc
