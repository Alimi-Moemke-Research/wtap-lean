module

public import Uniform.Frontier.BinaryKernel

@[expose] public section

/-! Digitwise superadditivity on a finite grid. This file uses kernel reduction
on natural numbers. The high bit of each 40-bit lane tests one comparison.
No agreement with a machine integer implementation is assumed. -/
namespace WTAP.BinaryEnvelope.Packed

def base : Nat := 1099511627776
def half : Nat := 549755813888
def cap : Nat := 274877906944

def lane (x j : Nat) := (x >>> (40*j)) % base
def ones (n : Nat) := ((1 <<< (40*n)) - 1) / (base - 1)

/-- The digits of x must be below 2^38. -/
def bounded (x n : Nat) : Bool := x &&& ((base-cap)*ones n) == 0

/-- Add a repeated offset, then subtract whole lanes. The two high zero bits of
the input ensure neither operation propagates a carry or borrow across lanes. -/
def compare (x n i : Nat) : Bool :=
  let v := x >>> (40*i)
  let t := ones (n-i)
  let z := v + (half - v%base)*t - x % (1 <<< (40*(n-i)))
  z &&& (half*t) == half*t

def allRows (f : Nat → Bool) (n : Nat) : Bool :=
  n.rec true fun i a => a && f i

theorem allRows_sound {f : Nat → Bool} {n : Nat} (h : allRows f n = true) (i : Nat)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have H := Bool.and_eq_true_iff.mp (show (allRows f n && f n) = true from h)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
    · exact H.2
    · exact ih H.1 hlt

def verify (x n : Nat) : Bool :=
  bounded x n && allRows (compare x n) n

private theorem lane_val (x j : Nat) : lane x j = x / base^j % base := by
  rw [lane,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
  rfl

private theorem lane_zero (x : Nat) : lane x 0 = x % base := by
  rw [lane_val, Nat.pow_zero, Nat.div_one]

private theorem lane_succ (x j : Nat) : lane x (j+1) = lane (x/base) j := by
  rw [lane_val,lane_val,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm base]

theorem lane_shift (x i j : Nat) : lane (x >>> (40*i)) j = lane x (i+j) := by
  rw [lane,lane,Nat.mul_add,Nat.shiftRight_add]

private theorem shift_val (n : Nat) : 1 <<< (40*n) = base^n := by
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_mul]
  rfl

private theorem one_id (n : Nat) : (base-1)*ones n + 1 = base^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ones,shift_val,Nat.pow_succ,← ih]
    have h : ((base - 1)*ones n + 1)*base - 1 = (base-1)*(base*ones n+1) := by
      unfold base
      omega
    rw [h,Nat.mul_div_cancel_left _ (by decide : 0 < base-1)]
    unfold base
    omega

private theorem ones_succ (n : Nat) : ones (n+1) = 1+base*ones n := by
  have h := one_id (n+1)
  rw [Nat.pow_succ,← one_id n] at h
  unfold base at h ⊢
  omega

private theorem lane_rep {c j n : Nat} (hc : c < base) (hj : j < n) :
    lane (c * ones n) j = c := by
  induction j generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [ones_succ,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm c base,
          Nat.mul_assoc,lane_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [ones_succ,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm c base,
          Nat.mul_assoc,lane_succ,Nat.add_mul_div_left _ _ (by decide : 0 < base),
          Nat.div_eq_of_lt hc,Nat.zero_add,ih (by omega)]

private theorem lane_mod {x n j : Nat} (hj : j < n) :
    lane (x % (1 <<< (40*n))) j = lane x j := by
  rw [shift_val,lane_val,lane_val]
  have hi : n = j + (1 + (n-(j+1))) := by omega
  rw [hi,Nat.pow_add, Nat.mod_mul_right_div_self, Nat.pow_add, Nat.pow_one, Nat.mod_mul_right_mod]

private theorem lane_and (x y j : Nat) :
    lane (x &&& y) j = (lane x j &&& lane y j) := by
  have h (z : Nat) : lane z j = (z >>> (40*j)) % 2^40 := by rfl
  rw [h,h,h]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_shiftRight]
  cases decide (k < 40) <;> simp

theorem lane_lt (x j : Nat) : lane x j < base := Nat.mod_lt _ (by decide)

theorem bound {x n : Nat} (h : bounded x n = true) (j : Nat) (hj : j < n) :
    lane x j < cap := by
  have he : x &&& ((base-cap)*ones n) = 0 := eq_of_beq h
  have hl := congrArg (fun z => lane z j) he
  rw [lane_and,lane_rep (by decide : base-cap < base) hj] at hl
  have z : lane 0 j = 0 := by rw [lane_val, Nat.zero_div, Nat.zero_mod]
  rw [z] at hl
  have h34 := congrArg (fun z => Nat.testBit z 38) hl
  have h35 := congrArg (fun z => Nat.testBit z 39) hl
  have t34 : Nat.testBit (base-cap) 38 = true := by decide
  have t35 : Nat.testBit (base-cap) 39 = true := by decide
  rw [Nat.testBit_and,t34,Bool.and_true,(show Nat.testBit 0 38 = false by decide),Nat.testBit_eq_decide_div_mod_eq,
     decide_eq_false_iff_not] at h34
  rw [Nat.testBit_and,t35,Bool.and_true,(show Nat.testBit 0 39 = false by decide),Nat.testBit_eq_decide_div_mod_eq,
     decide_eq_false_iff_not] at h35
  have hh := lane_lt x j
  unfold base at hh
  unfold cap
  omega

private theorem guard {z n : Nat} (h : z &&& (half*ones n) = half*ones n)
    (j : Nat) (hj : j < n) : half ≤ lane z j := by
  have hl := congrArg (fun k => lane k j) h
  rw [lane_and,lane_rep (by decide : half < base) hj] at hl
  have hh := congrArg (fun z => Nat.testBit z 39) hl
  have t : Nat.testBit half 39 = true := by decide
  rw [Nat.testBit_and,t,Bool.and_true,Nat.testBit_eq_decide_div_mod_eq,
     decide_eq_true_eq] at hh
  unfold half
  omega

private theorem lane_add {x y j : Nat} (ok : ∀ i ≤ j, lane x i + lane y i < base) :
    lane (x+y) j = lane x j + lane y j := by
  induction j generalizing x y with
  | zero =>
    have h := ok 0 (Nat.zero_le _)
    rw [lane_zero,lane_zero] at h
    rw [lane_zero,lane_zero,lane_zero,Nat.add_mod,Nat.mod_eq_of_lt h]
  | succ j ih =>
    have h := ok 0 (Nat.zero_le _)
    rw [lane_zero,lane_zero] at h
    have eq : (x+y)/base = x/base + y/base := by
      have he : x+y = x%base + y%base + base*(x/base+y/base) := by
        have hx := Nat.mod_add_div x base
        have hy := Nat.mod_add_div y base
        unfold base at *
        omega
      rw [he,Nat.add_mul_div_left _ _ (by decide : 0 < base),Nat.div_eq_of_lt h,Nat.zero_add]
    rw [lane_succ,eq,lane_succ,lane_succ]
    apply ih
    intro i hi
    rw [← lane_succ,← lane_succ]
    exact ok _ (by omega)

private theorem diff {x y : Nat} (le : y ≤ x) (h : y%base ≤ x%base) :
    x-y = x%base - y%base + base*(x/base-y/base) := by
  have hx := Nat.mod_add_div x base
  have hy := Nat.mod_add_div y base
  have hd := Nat.div_le_div_right (c:=base) le
  unfold base at *
  omega

private theorem lane_sub {x y j : Nat} (ok : ∀ i ≤ j, lane y i ≤ lane x i) (le : y ≤ x) :
    lane (x-y) j + lane y j = lane x j := by
  induction j generalizing x y with
  | zero =>
    have h := ok 0 (Nat.zero_le _)
    rw [lane_zero,lane_zero] at h
    have ht := Nat.mod_lt x (by decide : 0 < base)
    rw [lane_zero,lane_zero,lane_zero,diff le h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    omega
  | succ j ih =>
    have h := ok 0 (Nat.zero_le _)
    rw [lane_zero,lane_zero] at h
    have ht := Nat.mod_lt x (by decide : 0 < base)
    rw [lane_succ,diff le h,Nat.add_mul_div_left _ _ (by decide : 0 < base),
        Nat.div_eq_of_lt (by omega),Nat.zero_add,lane_succ,lane_succ]
    apply ih
    · intro i hi
      rw [← lane_succ,← lane_succ]
      exact ok _ (by omega)
    · exact Nat.div_le_div_right le

theorem compare_sound {x n i : Nat} (hb : bounded x n = true)
    (hc : compare x n i = true) {j : Nat} (hj : i+j < n) :
    lane x i + lane x j ≤ lane x (i+j) := by
  let v := x >>> (40*i)
  let t := (half - lane x i)*ones (n-i)
  let y := x % (1 <<< (40*(n-i)))
  have ht := bound hb i (by omega)
  have hc' : half - lane x i < base := by unfold half base; omega
  have hguard : half ≤ lane (v+t-y) j := by
    apply guard (n := n-i) _ j (by omega)
    exact eq_of_beq hc
  have key (k : Nat) (hk : k ≤ j) :
      lane (v+t) k = lane x (i+k) + (half-lane x i) := by
    rw [lane_add]
    · unfold v t
      rw [lane_shift, lane_rep hc' (by omega)]
    · intro l hl
      unfold v t
      rw [lane_shift, lane_rep hc' (by omega)]
      have hh := bound hb (i+l) (by omega)
      unfold cap at hh
      unfold half base
      omega
  have hle : y ≤ v+t := by
    apply Nat.le_of_not_gt
    intro hy
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hy),lane_val,Nat.zero_div,Nat.zero_mod] at hguard
    exact (by decide : ¬ half ≤ 0) hguard
  have hno : ∀ l ≤ j, lane y l ≤ lane (v+t) l := by
    intro l hl
    unfold y
    rw [key l hl,lane_mod (by omega)]
    have hh := bound hb l (by omega)
    unfold cap at hh ht
    unfold half
    omega
  have eq := lane_sub hno hle
  rw [key j (Nat.le_refl j)] at eq
  have hy : lane y j = lane x j := lane_mod (by omega)
  rw [hy] at eq
  unfold half at eq hguard
  unfold cap at ht
  omega

theorem superadditive {x n : Nat} (h : verify x n = true) {i j : Nat}
    (hij : i+j < n) : lane x i + lane x j ≤ lane x (i+j) := by
  obtain ⟨hb,hc⟩ := Bool.and_eq_true_iff.mp h
  exact compare_sound hb (allRows_sound hc i (by omega)) hij


/-- A finite column of signed integer entries with nonnegative values. -/
def decode (x n : Nat) : Array Int := Array.ofFn (fun j : Fin n => (lane x j.val : Int))

@[simp] theorem size_decode (x n : Nat) : (decode x n).size = n := by
  simp [decode]

theorem raw_decode (x n j : Nat) (hj : j < n) :
    raw (decode x n) j = (lane x j : Int) := by
  simp [raw, getElem?_pos, decode, hj]

/-- Comparison of two packed columns on the first n rows. -/
def leRows (x y n : Nat) : Bool :=
  let m := half * ones n
  bounded x n && bounded y n &&
    ((y + m - x % (1 <<< (40*n))) &&& m == m)

theorem leRows_sound {x y n : Nat} (h : leRows x y n = true) (j : Nat) (hj : j < n) :
    lane x j ≤ lane y j := by
  obtain ⟨hb,hh⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hb
  let v := y + half*ones n
  let z := x % (1 <<< (40*n))
  have hg : half ≤ lane (v-z) j := guard (eq_of_beq hh) j hj
  have key (k : Nat) (hk : k ≤ j) :
      lane v k = lane y k + half := by
    unfold v
    rw [lane_add]
    · rw [lane_rep (by decide : half < base) (by omega)]
    · intro l hl
      rw [lane_rep (by decide : half < base) (by omega)]
      have hh := bound hy l (by omega)
      unfold cap at hh
      unfold half base
      omega
  have hle : z ≤ v := by
    apply Nat.le_of_not_gt
    intro hz
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hz),lane_val,Nat.zero_div,Nat.zero_mod] at hg
    exact (by decide : ¬ half ≤ 0) hg
  have hno : ∀ l ≤ j, lane z l ≤ lane v l := by
    intro l hl
    unfold z
    rw [key l hl,lane_mod (by omega)]
    have hh := bound hx l (by omega)
    unfold cap at hh
    unfold half
    omega
  have eq := lane_sub hno hle
  rw [key j (Nat.le_refl j)] at eq
  have hz : lane z j = lane x j := lane_mod hj
  rw [hz] at eq
  omega

end WTAP.BinaryEnvelope.Packed
#print axioms WTAP.BinaryEnvelope.Packed.superadditive
#print axioms WTAP.BinaryEnvelope.Packed.leRows_sound
