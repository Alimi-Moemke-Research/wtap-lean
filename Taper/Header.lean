module

public import Sharp.Packed
public import Uniform.Frontier.BinarySlices

@[expose] public section

/-!
# Structural checks for packed sliced certificates

Each profile stores one envelope and both bonus columns as base-2^40
digits. Its second envelope is the reflected complement of the first.
For a grid of size M = 2B the only integral splits inside a branch
interval are its endpoints, so two budget checks suffice.
-/
namespace WTAP.Taper

open BinaryEnvelope BinaryEnvelope.Packed
set_option maxHeartbeats 2000000

structure Params where
  N : Nat
  W : Nat
  M : Nat
  B : Nat
  Q : Nat
  C : Nat
  g : Nat
  μ : Nat
  k : Nat
  cuts : Array Nat

structure Profile where
  w : Nat
  p : Nat
  q : Nat

def opposite (d : Params) (w : Nat) : Array Int :=
  Array.ofFn fun i : Fin (d.W+1) => (d.g : Int) - (lane w (d.W-i.val) : Int)

def Profile.unpack (z : Profile) (d : Params) (b : Nat) : Block :=
  ⟨decode z.w (d.W+1), opposite d z.w, decode z.p (d.B+2+b), decode z.q (d.B+1-b)⟩

def good (d : Params) (i : Nat) (z : Profile) : Bool :=
  (lane z.w 0 == 0) && (lane z.w d.W == d.g) &&
  leRows z.w (z.w >>> 40) d.W &&
  (lane z.p 0 == 0) && (lane z.q 0 == 0) &&
  decide (lane z.p (d.B+i) + lane z.q (d.B-i) ≤ d.k) &&
  decide (lane z.p (d.B+1+i) + lane z.q (d.B-1-i) ≤ d.k) &&
  verify z.p (d.B+2+i) && verify z.q (d.B+1-i)

def Profiles (d : Params) (lo n : Nat) :=
  (i : Nat) → lo ≤ i → i < lo+n → {z : Profile // good d i z = true}

def single {d : Params} {lo : Nat} (z : Profile) (h : good d lo z = true) : Profiles d lo 1 :=
  fun i hl hr => ⟨z,by rwa [show i = lo by omega]⟩

def pair {d : Params} {lo n : Nat} (l : Profiles d lo n) (r : Profiles d (lo+n) n) :
    Profiles d lo (2*n) :=
  fun i hl hr => if e : i < lo+n then l i hl e else r i (by omega) (by omega)

abbrev All (d : Params) := Profiles d 0 d.B
abbrev Potentials (d : Params) := Fin d.Q → Nat

def make (d : Params) (p : All d) (y : Potentials d) : Slices where
  base := {
    N := d.N, W := d.W, M := d.M, B := d.B, C := d.C
    g := d.g, μ := d.μ, k := d.k, y := #[]
    rows := Array.ofFn fun i : Fin d.B =>
      (p i.val (Nat.zero_le _) (by simp)).val.unpack d i.val
  }
  cuts := d.cuts
  y := Array.ofFn fun i => decode (y i) (d.N+1)

/-- This check covers the scalar constants, cut positions, boundary
values and the ordering within and between potential rows. -/
def boundaries (d : Params) (y : Potentials d) : Prop :=
  0 < d.N ∧ 0 < d.W ∧ 0 < d.C ∧ 0 < d.B ∧ d.M = 2*d.B ∧
  0 < d.Q ∧ d.cuts.size = d.Q+1 ∧ d.cuts[0]?.getD 0 = 0 ∧ d.cuts[d.Q]?.getD 0 = d.M ∧
  (∀ i : Fin d.Q, d.cuts[i.val]?.getD 0 < d.cuts[i.val+1]?.getD 0) ∧
  (∀ i : Fin d.Q, lane (y i) 0 = d.C ∧ lane (y i) d.N + d.k ≤ d.μ ∧
    leRows (y i >>> 40) (y i) d.N = true) ∧
  ∀ i : Fin (d.Q-1),
    leRows (y ⟨i.val,by omega⟩) (y ⟨i.val+1,by omega⟩) (d.N+1) = true

instance (d : Params) (y : Potentials d) : Decidable (boundaries d y) := by
  unfold boundaries
  infer_instance

private theorem lookup {α : Type} {n i : Nat} (f : Fin n → α) (a : α) (h : i < n) :
    (Array.ofFn f)[i]?.getD a = f ⟨i,h⟩ := by simp [h]

theorem opp (d : Params) (x j : Nat) (h : j ≤ d.W) :
    raw (opposite d x) j = (d.g : Int) - (lane x (d.W-j) : Int) := by
  have hj : j < d.W+1 := by omega
  simp [raw,opposite,hj]

theorem decoded (d : Params) (p : All d) (y : Potentials d) (i : Nat) (hi : i < d.Q) :
    (make d p y).row i = decode (y ⟨i,hi⟩) (d.N+1) := by
  simp only [make,Slices.row]
  exact lookup (fun j => decode (y j) (d.N+1)) #[] hi

theorem get (d : Params) (p : All d) (y : Potentials d) (i b : Nat) (hb : b < d.B) :
    (((make d p y).atRow i).rows[b]?).getD default =
      (p b (Nat.zero_le _) (by simpa using hb)).val.unpack d b := by
  simp only [make,Slices.atRow]
  exact lookup (fun j : Fin d.B =>
    (p j.val (Nat.zero_le _) (by simp)).val.unpack d j.val) default hb

private theorem bonus_ok {x n : Nat} (h : verify x n = true) (h0 : lane x 0 = 0)
    {k : Nat} (he : n = k+1) :
    (decode x n).size = k+1 ∧ raw (decode x n) 0 = 0 ∧
    (∀ i : Fin (k+1), 0 ≤ raw (decode x n) i.val) ∧
    ∀ i j : Fin (k+1), i.val+j.val ≤ k →
      raw (decode x n) i.val + raw (decode x n) j.val ≤ raw (decode x n) (i.val+j.val) := by
  refine ⟨by rw [size_decode,he],?_,?_,?_⟩
  · rw [raw_decode _ _ _ (by omega),h0]; rfl
  · intro j
    rw [raw_decode _ _ _ (by omega)]; exact Int.natCast_nonneg _
  · intro i j hij
    rw [raw_decode _ _ _ (by omega),raw_decode _ _ _ (by omega),raw_decode _ _ _ (by omega)]
    exact Int.ofNat_le.mpr (superadditive h (i:=i.val) (j:=j.val) (by omega))

private theorem profiles (d : Params) (p : All d) (y : Potentials d) (hM : d.M = 2*d.B)
    (i : Nat) (b : Fin d.B) : ((make d p y).atRow i).blockChecks b.val := by
  have hb : b.val < d.B := b.isLt
  have hb' : b.val < 0+d.B := by omega
  let z := (p b.val (Nat.zero_le _) hb').val
  have hz : good d b.val z = true := (p b.val (Nat.zero_le _) hb').property
  simp only [good,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hz
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz0,hz1⟩,hm⟩,hp⟩,hq⟩,ha⟩,hc⟩,hvp⟩,hvq⟩ := hz
  have mon (j : Nat) (hj : j < d.W) : lane z.w j ≤ lane z.w (j+1) := by
    have hh := leRows_sound hm _ hj
    rw [show 40 = 40*1 by rfl,lane_shift, Nat.add_comm] at hh
    exact hh
  have H := get d p y i b.val b.isLt
  change _ = z.unpack d b.val at H
  generalize he : (make d p y).atRow i = D at H ⊢
  have hw : D.W = d.W := by rw [← he]; rfl
  have hm' : D.M = d.M := by rw [← he]; rfl
  have hg : D.g = d.g := by rw [← he]; rfl
  have hk : D.k = d.k := by rw [← he]; rfl
  have hB : D.B = d.B := by rw [← he]; rfl
  have hwidth : D.width = 1 := by
    rw [Data.width,hm',hB,hM,Nat.div_self (by omega)]
  have hl : D.left b.val = d.B+b.val := by
    rw [Data.left,hwidth,hm',Nat.mul_one]; omega
  have h0 : D.cap b.val false = d.B+1+b.val := by simp [Data.cap,hl,hwidth]; omega
  have h1 : D.cap b.val true = d.B-b.val := by simp [Data.cap,hl,hm']; omega
  refine ⟨?_,?_,?_⟩
  · intro j
    cases j
    · unfold Data.sideChecks
      rw [h0,hw]
      simp only [Data.env,Data.pay,H,Profile.unpack,hm',hg,
        Bool.false_eq_true, ite_false]
      have pp := bonus_ok hvp hp (k:=d.B+1+b.val) (by omega)
      refine ⟨by omega,size_decode _ _,pp.1,?_,?_,?_,pp.2⟩
      · rw [raw_decode _ _ _ (by omega),hz0]; rfl
      · rw [raw_decode _ _ _ (by omega),hz1]
      · intro t
        rw [raw_decode _ _ _ (by omega),raw_decode _ _ _ (by omega)]
        exact Int.ofNat_le.mpr (mon _ t.isLt)
    · unfold Data.sideChecks
      rw [h1,hw]
      simp only [Data.env,Data.pay,H,Profile.unpack,hm',hg,ite_true]
      have pp := bonus_ok hvq hq (k:=d.B-b.val) (by omega)
      refine ⟨by omega,by simp [opposite],pp.1,?_,?_,?_,pp.2⟩
      · rw [opp _ _ _ (by omega),Nat.sub_zero,hz1]; omega
      · rw [opp _ _ _ (by omega),Nat.sub_self,hz0]; omega
      · intro t
        rw [opp _ _ _ (by omega),opp _ _ _ (by omega)]
        have hh := mon (d.W-(t.val+1)) (by omega)
        rw [show d.W-(t.val+1)+1 = d.W-t.val by omega] at hh
        omega
  · rw [hw]
    intro t
    simp only [Data.env,H,Profile.unpack,hg,Bool.false_eq_true,ite_false,ite_true]
    rw [opp _ _ _ (by omega),raw_decode _ _ _ (by omega),show d.W-(d.W-t.val) = t.val by omega]
    omega
  · rw [hm']
    intro t ht ht'
    rw [hl] at ht
    rw [hl,hwidth] at ht'
    simp only [Data.pay,H,Profile.unpack,hk,Bool.false_eq_true,ite_false,ite_true]
    rw [raw_decode _ _ _ (by omega),raw_decode _ _ _ (by omega)]
    rcases (show t.val = d.B+b.val ∨ t.val = d.B+1+b.val by omega) with hh|hh
    · rw [hh,show d.M-(d.B+b.val) = d.B-b.val by omega]; omega
    · rw [hh,show d.M-(d.B+1+b.val) = d.B-1-b.val by omega]; omega

theorem valid_shape (d : Params) (p : All d) (y : Potentials d) (h : boundaries d y) :
    (make d p y).shape := by
  obtain ⟨_,_,_,_,_,hQ,hs,hz,hf,inc,_,hc⟩ := h
  have n : (make d p y).y.size = d.Q := by simp [make]
  unfold Slices.shape
  rw [n]
  refine ⟨hQ,hs,hz,hf,?_⟩
  intro i
  refine ⟨inc i,?_⟩
  intro he j
  have hj : j.val < d.N+1 := j.isLt
  rw [decoded _ _ _ _ i.isLt,decoded _ _ _ _ he,raw_decode _ _ _ hj,raw_decode _ _ _ hj]
  exact Int.ofNat_le.mpr (leRows_sound (hc ⟨i.val,by omega⟩) _ hj)

theorem header (d : Params) (p : All d) (y : Potentials d) (h : boundaries d y)
    (i : Nat) (hi : i < (make d p y).y.size) :
    ((make d p y).atRow i).header = true := by
  have hn : i < d.Q := by simpa [make] using hi
  obtain ⟨hN,hW,hC,hB,hM,_,_,_,_,_,hy,_⟩ := h
  obtain ⟨ha,hb,hc⟩ := hy ⟨i,hn⟩
  apply decide_eq_true
  refine ⟨hN,hW,?_,hC,hB,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,profiles d p y hM i⟩
  · change 0 < d.M
    omega
  · change d.M = 2*(d.M/2)
    omega
  · change d.M/2 + d.B*(d.M/(2*d.B)) = d.M
    rw [hM,Nat.div_self (by omega),Nat.mul_one]
    omega
  · exact Int.natCast_nonneg d.g
  · exact Int.natCast_nonneg d.μ
  · exact Int.natCast_nonneg d.k
  · change ((make d p y).row i).size = d.N+1
    rw [decoded _ _ _ _ hn, size_decode]
  · change raw ((make d p y).row i) 0 = (d.C : Int)
    rw [decoded _ _ _ _ hn,raw_decode _ _ _ (by omega),ha]
  · change raw ((make d p y).row i) d.N ≤ (d.μ : Int) - (d.k : Int)
    rw [decoded _ _ _ _ hn,raw_decode _ _ _ (by omega)]
    omega
  · intro j
    have hj : j.val < d.N := j.isLt
    change raw ((make d p y).row i) (j.val+1) ≤ raw ((make d p y).row i) j.val
    rw [decoded _ _ _ _ hn,raw_decode _ _ _ (by omega),raw_decode _ _ _ (by omega)]
    have hh := leRows_sound hc _ hj
    rw [show 40 = 40*1 by rfl,lane_shift,Nat.add_comm] at hh
    exact Int.ofNat_le.mpr hh
  · simp [make,Slices.atRow]

end WTAP.Taper
