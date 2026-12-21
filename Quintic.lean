module
public import Uniform.Frontier.BinarySliced

/-! # A positivity test for polynomials of degree at most five

The samples are taken at 0, 1/5, …, 1 on an affine copy of the input
interval. All six values are scaled by a common positive constant to
obtain integers. The test converts them into the coefficients of
120 times the scaled polynomial in the basis xⁱ (1-x)⁵⁻ⁱ. Nonnegative
coefficients therefore suffice. The interpolation identity below proves
the conversion for every polynomial in the stated degree range. -/
@[expose] public section
namespace WTAP.Quartic
noncomputable section
set_option maxHeartbeats 1000000

def test (f : ℤ → ℤ) : Bool :=
  let a := f 0
  let b := f 1
  let c := f 2
  let d := f 3
  let e := f 4
  let g := f 5
  decide (0 ≤ a ∧ 0 ≤ g ∧
    0 ≤ -770*a+3000*b-3000*c+2000*d-750*e+120*g ∧
    0 ≤ 1345*a-7250*b+14750*c-11500*d+4625*e-770*g ∧
    0 ≤ -770*a+4625*b-11500*c+14750*d-7250*e+1345*g ∧
    0 ≤ 120*a-750*b+2000*c-3000*d+3000*e-770*g)

/-- A Horner representation with all coefficients above degree n zero. -/
def Shape (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ a b c d e g : ℝ, (n < 5 → g=0) ∧ (n < 4 → e=0) ∧ (n < 3 → d=0) ∧
    (n < 2 → c=0) ∧ (n < 1 → b=0) ∧
    ∀ x, f x = a+x*(b+x*(c+x*(d+x*(e+x*g))))

variable {n : ℕ} {f g : ℝ → ℝ}

theorem Shape.const (n : ℕ) (a : ℝ) : Shape n (fun _ => a) := by
  refine ⟨a,0,0,0,0,0,by simp,by simp,by simp,by simp,by simp,?_⟩
  simp

theorem Shape.line (n : ℕ) (a b : ℝ) : Shape (n+1) (fun x => a + b*x) := by
  refine ⟨a,b,0,0,0,0,by simp,by simp,by simp,by simp,by simp,?_⟩
  simp [mul_comm]

theorem Shape.scale (h : Shape n f) (s : ℝ) : Shape n (fun x => s * f x) := by
  obtain ⟨a,b,c,d,e,t,h5,h4,h3,h2,h1,h⟩ := h
  refine ⟨s*a,s*b,s*c,s*d,s*e,s*t,?_,?_,?_,?_,?_,?_⟩
  · intro l; rw [h5 l,mul_zero]
  · intro l; rw [h4 l,mul_zero]
  · intro l; rw [h3 l,mul_zero]
  · intro l; rw [h2 l,mul_zero]
  · intro l; rw [h1 l,mul_zero]
  · intro x; dsimp only; rw [h]; ring

theorem Shape.add (h : Shape n f) (k : Shape n g) : Shape n (fun x => f x + g x) := by
  obtain ⟨a,b,c,d,e,t,h5,h4,h3,h2,h1,h⟩ := h
  obtain ⟨u,v,w,r,s,z,k5,k4,k3,k2,k1,k⟩ := k
  refine ⟨a+u,b+v,c+w,d+r,e+s,t+z,?_,?_,?_,?_,?_,?_⟩
  · intro l; rw [h5 l,k5 l,add_zero]
  · intro l; rw [h4 l,k4 l,add_zero]
  · intro l; rw [h3 l,k3 l,add_zero]
  · intro l; rw [h2 l,k2 l,add_zero]
  · intro l; rw [h1 l,k1 l,add_zero]
  · intro x; dsimp only; rw [h,k]; ring

theorem Shape.sub (h : Shape n f) (k : Shape n g) : Shape n (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (k.scale (-1))

theorem Shape.mul (h : Shape n f) (k : Shape 1 g) (hn : n < 5 := by decide) :
    Shape (n+1) (fun x => g x * f x) := by
  obtain ⟨a,b,c,d,e,t,h5,h4,h3,h2,h1,h⟩ := h
  obtain ⟨u,v,w,r,s,z,k5,k4,k3,k2,k1,k⟩ := k
  simp only [k2 (by decide),k3 (by decide),k4 (by decide),k5 (by decide),
    mul_zero,add_zero] at k
  refine ⟨a*u,b*u+a*v,c*u+b*v,d*u+c*v,e*u+d*v,e*v,?_,?_,?_,?_,?_,?_⟩
  · intro l; rw [h4 (by omega),zero_mul]
  · intro l; rw [h4 (by omega),h3 (by omega),zero_mul,zero_mul,add_zero]
  · intro l; rw [h3 (by omega),h2 (by omega),zero_mul,zero_mul,add_zero]
  · intro l; rw [h2 (by omega),h1 (by omega),zero_mul,zero_mul,add_zero]
  · omega
  · intro x; dsimp only; rw [h,k,h5 hn]; ring

private theorem interpolation (h : Shape 5 f) (x : ℝ) :
    120*f x =
      120*f 0*(1-x)^5 +
      (-770*f 0+3000*f (1/5)-3000*f (2/5)+2000*f (3/5)-750*f (4/5)+120*f 1)*x*(1-x)^4 +
      (1345*f 0-7250*f (1/5)+14750*f (2/5)-11500*f (3/5)+4625*f (4/5)-770*f 1)*x^2*(1-x)^3 +
      (-770*f 0+4625*f (1/5)-11500*f (2/5)+14750*f (3/5)-7250*f (4/5)+1345*f 1)*x^3*(1-x)^2 +
      (120*f 0-750*f (1/5)+2000*f (2/5)-3000*f (3/5)+3000*f (4/5)-770*f 1)*x^4*(1-x) +
      120*f 1*x^5 := by
  obtain ⟨a,b,c,d,e,t,_,_,_,_,_,h⟩ := h
  simp only [h]
  ring

/-- Nonnegative integer coefficients imply nonnegativity on the entire
unit interval. No condition on the polynomial away from that interval
enters the sign argument. -/
theorem sound {F : ℤ → ℤ} {S : ℝ} (h : Shape 5 f)
    (hs : 0 < S) (hf : ∀ i : ℤ, (F i : ℝ) = S * f (i/5)) (ht : test F = true)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ f x := by
  have he := interpolation (h.scale S) x
  have h0 := hf 0
  have h1 := hf 1
  have h2 := hf 2
  have h3 := hf 3
  have h4 := hf 4
  have h5 := hf 5
  norm_num at h0 h1 h2 h3 h4 h5
  rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5] at he
  unfold test at ht
  obtain ⟨ha,hg,hb,hc,hd,hh⟩ := of_decide_eq_true ht
  have hz : 0 ≤ 120 * (S * f x) := by
    rw [he]
    have hn := hx.1
    have hu := sub_nonneg.mpr hx.2
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_
    · exact mul_nonneg (mul_nonneg (by norm_num) (by exact_mod_cast ha)) (pow_nonneg hu _)
    · exact mul_nonneg (mul_nonneg (by exact_mod_cast hb) hn) (pow_nonneg hu _)
    · exact mul_nonneg (mul_nonneg (by exact_mod_cast hc) (pow_nonneg hn _)) (pow_nonneg hu _)
    · exact mul_nonneg (mul_nonneg (by exact_mod_cast hd) (pow_nonneg hn _)) (pow_nonneg hu _)
    · exact mul_nonneg (mul_nonneg (by exact_mod_cast hh) (pow_nonneg hn _)) hu
    · exact mul_nonneg (mul_nonneg (by norm_num) (by exact_mod_cast hg)) (pow_nonneg hn _)
  exact nonneg_of_mul_nonneg_right (by linarith only [hz] : 0 ≤ S * f x) hs

end
end WTAP.Quartic
