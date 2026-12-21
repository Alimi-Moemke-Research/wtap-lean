module

public import Taper.Interval
public import Taper.Inputs
public import Sharp.Sound

@[expose] public section

/-!
# From checked profiles to binary rounding

Each side of each profile certifies the activation intervals clipped at
that side's cap. A singleton interval uses its one vertical edge. The
reflected envelope is identified with a separately packed row so the
same proof applies on both sides.
-/
namespace WTAP.Taper

open BinaryEnvelope BinaryEnvelope.Packed

def Pass (d : Params) (ys : Potentials d) (w p cap : Nat) : Prop :=
  Vals d ys w ∧ knot p 0 = 0 ∧ ∀ i : Fin d.Q,
    let L := d.cuts[i.val]?.getD 0
    let H := min (d.cuts[i.val+1]?.getD 0) cap
    Tested d (ys i) w p L H ∧ (L = H → Exam d (ys i) w (vert d (ys i) p L))

def Ready (d : Params) (ys : Potentials d) (b : Nat) (z : Profile) : Prop :=
  ∃ u : Nat, mirror d z.w u = true ∧ Pass d ys z.w z.p (d.B+1+b) ∧ Pass d ys u z.q (d.B-b)

private theorem Pass.grid {d : Params} {ys : Potentials d} {ps : All d}
    {w p cap b : Nat} {s : Bool} (hd : Base d) (hb : boundaries d ys)
    (i : Fin d.Q) (hc : curveCheck d (ys i) = true) (h : Pass d ys w p cap)
    (hside : ((make d ps ys).atRow i.val).sideChecks b s)
    (hcap : ((make d ps ys).atRow i.val).cap b s = cap)
    (hw : ((make d ps ys).atRow i.val).env b s = decode w (d.W+1))
    (hp : ((make d ps ys).atRow i.val).pay b s = decode p (cap+1)) :
    Sharp.exactGrid ((make d ps ys).atRow i.val) ((make d ps ys).cut i.val)
      ((make d ps ys).cut (i.val+1)) b s := by
  obtain ⟨hy,hrate⟩ := row_ok hd hb i hc
  obtain ⟨⟨hw₀,hmid,hzero⟩,hp₀,ht⟩ := h
  obtain ⟨tested,singleton⟩ := ht i
  have hcM : cap ≤ d.M := by rw [← hcap]; exact hside.1
  obtain ⟨v,hv⟩ := ((make d ps ys).atRow i.val).envelope hd.hw hside
  have hmono := v.mono
  rw [hv,hw] at hmono
  have hv' : MonotoneOn (env d w) (Set.Iic 1) := by
    intro x hx z hz hxz
    exact hmono ⟨le_max_right _ _,max_le hx zero_le_one⟩
      ⟨le_max_right _ _,max_le hz zero_le_one⟩ (max_le_max hxz le_rfl)
  let H := min (d.cuts[i.val+1]?.getD 0) cap
  intro q r a hl hu hq hr ha he
  rw [hcap] at hq
  have hm : (0:ℝ) < d.M := Nat.cast_pos.mpr hd.hm
  have hu' : q ≤ (H:ℝ)/d.M := by
    rw [le_div_iff₀ hm,show (H:ℝ) = _ from Nat.cast_min _ _]
    exact le_min ((le_div_iff₀ hm).mp hu) ((le_div_iff₀ hm).mp hq)
  rw [hp,hw]
  have hrow : ((make d ps ys).atRow i.val).y = decode (ys i) (d.N+1) :=
    decoded d ps ys i.val i.isLt
  have hμ : (((make d ps ys).atRow i.val).μ:ℝ) = d.μ := Int.cast_natCast _
  rw [hrow,hμ]
  exact closed_interval hd hy hw₀ hp₀ hv' hmid hrate (hzero i) tested
    (min_le_right _ _) hcM singleton q r a hl hu' hr ha he

theorem valid_table {d : Params} {ys : Potentials d} {ps : All d} (hd : Base d)
    (hb : boundaries d ys) (hc : ∀ i : Fin d.Q, curveCheck d (ys i) = true)
    (hr : ∀ b : Nat, ∀ h : b < d.B, Ready d ys b (ps b (Nat.zero_le _) (by simpa using h)).val) :
    (make d ps ys).Valid Sharp.exactGrid := by
  refine ⟨valid_shape d ps ys hb,header d ps ys hb,?_⟩
  intro i hi b hbi s
  have hi' : i < d.Q := by simpa [make] using hi
  have hb' : b < d.B := hbi
  let z := (ps b (Nat.zero_le _) (by simpa using hb')).val
  have ready : Ready d ys b z := hr b hb'
  obtain ⟨u,hu,h₀,h₁⟩ := ready
  let D := (make d ps ys).atRow i
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hblocks⟩ :=
    of_decide_eq_true (header d ps ys hb i hi)
  have hside : D.sideChecks b s := (hblocks ⟨b,hbi⟩).1 s
  have hrow : D.rows[b]?.getD default = z.unpack d b := get d ps ys i b hb'
  have hM : d.M = 2*d.B := hb.2.2.2.2.1
  have hw : D.width = 1 := by
    change d.M/(2*d.B) = 1
    rw [hM,Nat.div_self (by omega)]
  have hl : D.left b = d.B+b := by
    rw [Data.left,hw,Nat.mul_one]
    change d.M/2 + b = d.B+b
    omega
  cases s
  · refine h₀.grid hd hb ⟨i,hi'⟩ (hc _) hside ?_ ?_ ?_
    · change D.cap b false = _
      simp [Data.cap,hl,hw]
      omega
    · change D.env b false = _
      simp [Data.env,hrow,Profile.unpack]
    · change D.pay b false = _
      simp only [Data.pay,hrow,Profile.unpack,Bool.false_eq_true,ite_false]
      rw [show d.B+2+b = d.B+1+b+1 by omega]
  · refine h₁.grid hd hb ⟨i,hi'⟩ (hc _) hside ?_ ?_ ?_
    · change D.cap b true = _
      simp [Data.cap,hl]
      change d.M-(d.B+b) = d.B-b
      omega
    · change D.env b true = _
      simp only [Data.env,hrow,Profile.unpack,ite_true]
      exact mirror_eq hu
    · change D.pay b true = _
      simp only [Data.pay,hrow,Profile.unpack,ite_true]
      rw [show d.B+1-b = d.B-b+1 by omega]

theorem complete {d : Params} {ys : Potentials d} {ps : All d} (hd : Base d)
    (hb : boundaries d ys) (hc : ∀ i : Fin d.Q, curveCheck d (ys i) = true)
    (hr : ∀ b : Nat, ∀ h : b < d.B, Ready d ys b (ps b (Nat.zero_le _) (by simpa using h)).val) :
    BinaryExpansion.BinaryRounding (make d ps ys).factor := by
  intro m E L _ _
  exact (Sharp.of_valid (valid_table hd hb hc hr)).binary

end WTAP.Taper

#print axioms WTAP.Taper.complete
