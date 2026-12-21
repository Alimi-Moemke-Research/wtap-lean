module

public import Uniform.Frontier.RealDecompFaceRay
public import Uniform.Frontier.RealDecompRun

@[expose] public section

/-! Locating a vertex using only separation, second part. Each iteration
adds an independent tight equation. Once the space of allowed directions
is zero the normalized point is integral, by integrality of the local box.
The linear algebra is only on the discovered rows. -/
namespace WTAP.Time.Decomp
open Finset Local Local.Separation WTAP.Frontier.Active
variable {K : KernelBound}
variable {L E : Type} [Fintype L] [Fintype E] [DecidableEq E]

def space (P : L → Finset E) (R : List (Row L E)) : Submodule ℝ (Vec L) where
  carrier := {z | z none = 0 ∧ ∀ r ∈ R, row P r z = 0}
  add_mem' ha hb := ⟨by rw [Pi.add_apply,ha.1,hb.1,add_zero],
    fun r hr => by rw [map_add,ha.2 r hr,hb.2 r hr,add_zero]⟩
  zero_mem' := ⟨rfl,fun _ _ => map_zero _⟩
  smul_mem' a _ ha := ⟨by rw [Pi.smul_apply,ha.1,smul_zero],
    fun r hr => by rw [map_smul,ha.2 r hr,smul_zero]⟩

noncomputable def free (P : L → Finset E) (R : List (Row L E)) :=
  Module.finrank ℝ (space P R)

variable {P : L → Finset E} {s : Sep L E} {x v : Data L} {R : List (Row L E)}
  {f k : ℕ}

omit [Fintype E] in
theorem free_bound (P : L → Finset E) (R : List (Row L E)) : free P R ≤ Fintype.card L := by
  by_contra! h
  have he : space P R = ⊤ := by
    refine Submodule.eq_of_le_of_finrank_le le_top ?_
    simpa only [Nat.lt_iff_add_one_le,free,finrank_top,Vec,Module.finrank_pi,Fintype.card_option] using h
  have hm : (1 : Vec L) ∈ space P R := by rw [he]; exact Submodule.mem_top
  exact one_ne_zero hm.1

theorem advance_drop {m : Move L E} (hv : Direction K P R v) (hm : Advance K P x v f m) :
    free P (m.r::R) < free P R := by
  have hsub : space P (m.r::R) ≤ space P R :=
    fun _ hz => ⟨hz.1,fun t ht => hz.2 t (List.mem_cons_of_mem _ ht)⟩
  by_contra! h
  have he := Submodule.eq_of_le_of_finrank_le hsub h
  have hv' : real v ∈ space P (m.r::R) := by
    rw [he]
    exact ⟨by simp [real,hv.mass],fun r hr => by rw [← cast_eval,hv.vanish r hr,Int.cast_zero]⟩
  have hh := hv'.2 m.r List.mem_cons_self
  rw [← cast_eval,Int.cast_eq_zero] at hh
  exact hm.cuts hh

def vertex (x : Data L) := univ.filter (fun l => 0 < x (some l))

theorem terminal (hi : OddIntegral P) (hx : Cone P (real x)) (hp : 0 < x none)
    (ht : ∀ r ∈ R, evalZ P x r = 0) (h0 : free P R ≤ 0) :
    Face P x (point (vertex x)) ∧ ∀ e, Hits P (vertex x) e := by
  obtain ⟨S,hS,_,hc⟩ := query_integral hi hx (query_start hx hp)
  have he : space P R = ⊥ :=
    (Submodule.eq_of_le_of_finrank_le bot_le (h0.trans (Nat.zero_le _))).symm
  have hm : real x - real x none • point S ∈ space P R := by
    refine ⟨by simp [point],fun r hr => ?_⟩
    have hh : row P r (real x) = 0 := by rw [← cast_eval,ht r hr,Int.cast_zero]
    rw [map_sub,map_smul,hh,tight_of_face hS r hh,smul_zero,sub_zero]
  rw [he,Submodule.mem_bot,sub_eq_zero] at hm
  have hp' : 0 < real x none := Int.cast_pos.mpr hp
  have hv : vertex x = S := by
    ext l
    simp only [vertex,mem_filter,mem_univ,true_and]
    have hr : 0 < x (some l) ↔ 0 < real x (some l) := Int.cast_pos.symm
    rw [hr,congrFun hm (some l),Pi.smul_apply,smul_eq_mul]
    by_cases h : l ∈ S <;> simp [point,h,hp']
  rw [hv]
  exact ⟨hS,hc⟩

variable [DecidableEq L]

/-- Result consists of the chosen vertex and the number of separator calls. -/
def walk (K : KernelBound) (lab : Fin (Fintype.card L) ≃ L) (P : L → Finset E) (s : Sep L E) (f : ℕ) :
    ℕ → List (Row L E) → Data L → Finset L × ℕ
  | 0, _, x => (vertex x,0)
  | k+1, R, x =>
    let v := dir lab P R
    let m := hop K P s x v f
    let z := walk K lab P s f k (m.r::R) m.y
    (z.1,m.count + z.2)

omit [DecidableEq L] in
theorem carry {m : Move L E} (hm : Advance K P x v f m)
    (hx : Cone P (real x)) {S : Finset L} (h : Face P m.y (point S)) :
    Face P x (point S) := by
  refine face_of_tight hx h.2.1 ?_
  intro r hr
  apply tight_of_face h r
  rw [← cast_eval,Int.cast_eq_zero] at hr ⊢
  exact hm.keep _ hr

omit [DecidableEq L] [Fintype L] in
theorem next_bound {x y : Data L} {A : ℕ} (h : y none ≤ (A:ℤ)*x none)
    (hf : A^(k+1+2) * (x none).toNat + 1 ≤ 2^f) :
    A^(k+2) * (y none).toNat + 1 ≤ 2^f := by
  have he : (y none).toNat ≤ A*(x none).toNat := by
    rw [Int.toNat_le, Int.natCast_mul]
    exact h.trans (mul_le_mul_of_nonneg_left (show x none ≤ ((x none).toNat:ℤ) by omega) (Int.natCast_nonneg _))
  apply le_trans _ hf
  rw [show k+1+2 = k+2+1 from rfl, pow_succ _ (k+2),mul_assoc]
  exact Nat.succ_le_succ (Nat.mul_le_mul_left _ he)

theorem walk_spec (K : KernelBound) (lab : Fin (Fintype.card L) ≃ L) (hi : OddIntegral P) (hs : IsSep P s) (hx : Cone P (real x)) (hp : 0 < x none)
    (ht : ∀ r ∈ R, evalZ P x r = 0) (hk : free P R ≤ k)
    (hc : R.length + k ≤ Fintype.card L)
    (hf : (capD K L E)^(k+2) * (x none).toNat + 1 ≤ 2^f) :
    let z := walk K lab P s f k R x
    Face P x (point z.1) ∧ (∀ e, Hits P z.1 e) ∧ z.2 ≤ k*(f+3) := by
  induction k generalizing x R with
  | zero =>
    obtain ⟨hS,hcov⟩ := terminal hi hx hp ht hk
    exact ⟨hS,hcov,Nat.zero_le _⟩
  | succ k ih =>
    let v := dir lab P R
    let m := hop K P s x v f
    have hv : Direction K P R v := dir_spec lab P R K (by omega)
    have hh : topD K x E ≤ 2^f := (Nat.succ_le_succ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right capD_pos (by omega : 2 ≤ k+1+2)))).trans hf
    have hm : Advance K P x v f m := hop_spec hs hx hp hv hh
    have ht' : ∀ r ∈ m.r::R, evalZ P m.y r = 0 := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact hm.active
      · exact hm.keep r (ht r hr)
    have hk' : free P (m.r::R) ≤ k :=
      Nat.le_of_lt_succ ((advance_drop hv hm).trans_le hk)
    obtain ⟨hS,hcov,hcnt⟩ := ih hm.feasible hm.pos ht' hk'
      (by rw [List.length_cons]; omega) (next_bound hm.cap hf)
    refine ⟨carry hm hx hS,hcov,?_⟩
    rw [Nat.succ_mul, Nat.add_comm (k*(f+3))]
    exact Nat.add_le_add hm.calls hcnt

def extra (K : KernelBound) (L E : Type) [Fintype L] [Fintype E] :=
  dim L + width K (matrixBits (Fintype.card L) (Fintype.card E))
def inner (K : KernelBound) (L E : Type) [Fintype L] [Fintype E] (b : ℕ) :=
  b + extra K L E * (Fintype.card L + 2) + 1

omit [DecidableEq E] [DecidableEq L] in
theorem extra_bits (he : Fintype.card E ≤ Fintype.card L) :
    capD K L E ≤ 2^extra K L E := by
  unfold extra capD mag
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (cap_bits he)

omit [DecidableEq E] [DecidableEq L] in
theorem inner_bits (he : Fintype.card E ≤ Fintype.card L) {b : ℕ}
    (hb : (x none).toNat ≤ 2^b) :
    (capD K L E)^(Fintype.card L+2) * (x none).toNat + 1 ≤ 2^inner K L E b := by
  unfold inner
  rw [pow_succ _ (b+_)]
  have hs : (capD K L E)^(Fintype.card L+2) * (x none).toNat ≤
      2^(b+extra K L E * (Fintype.card L+2)) := by
    rw [pow_add 2,mul_comm (2^b),pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (extra_bits he) _) hb
  have hp : 0 < 2^(b+extra K L E * (Fintype.card L+2)) := by positivity
  omega

def choose (K : KernelBound) (lab : Fin (Fintype.card L) ≃ L) (P : L → Finset E) (s : Sep L E) (b : ℕ) (x : Data L) :=
  walk K lab P s (inner K L E b) (Fintype.card L) [] x

theorem choose_spec (K : KernelBound) (lab : Fin (Fintype.card L) ≃ L) (hi : OddIntegral P) (hs : IsSep P s) (he : Fintype.card E ≤ Fintype.card L)
    (hx : Cone P (real x)) (hp : 0 < x none) {b : ℕ} (hb : (x none).toNat ≤ 2^b) :
    let z := choose K lab P s b x
    Face P x (point z.1) ∧ (∀ e, Hits P z.1 e) ∧
      z.2 ≤ Fintype.card L * (inner K L E b + 3) :=
  walk_spec K lab hi hs hx hp (by simp) (free_bound P []) (by simp) (inner_bits he hb)

end WTAP.Time.Decomp

#print axioms WTAP.Time.Decomp.choose_spec
