module

public import Uniform.Frontier.RealDecompLocal
public import Uniform.Frontier.RealDecompFaceRun

@[expose] public section

/-!
Choice lists for the local polytope, with explicit order on the augmented
labels and a separator for the augmented path table.
-/
namespace WTAP.Time.Decomp
open Finset Local Local.Separation Algorithm Price WTAP.Frontier.Active

variable {L E : Type} [Fintype L] [Fintype E] [DecidableEq E] [DecidableEq L]
  {P : L → Finset E}

def augmented (P : L → Finset E) : L ⊕ E → Finset E := Sum.elim P (fun e => {e})

def forget (S : Finset (L ⊕ E)) := univ.filter (fun l => Sum.inl l ∈ S)

omit [Fintype E] in
theorem forget_eq (S : Finset (L ⊕ E)) : forget S = project S := by
  ext l
  simp [forget]

/-- Externally stored list. The argument x is the initial integer vector,
and every probability equals its positive numerator divided by the common
denominator. Outcomes are lists of original labels. -/
structure Choice (L : Type) where
  entries : List (Finset L × ℤ)
  denom : ℕ
  tests : ℕ
  solves : ℕ

def emit (r : Result (L ⊕ E) × ℕ) (x : Data (L ⊕ E)) : Choice L :=
  ⟨r.1.data.map (fun t => (forget t.1,t.2)), Output.den r.1 x, r.1.tests+r.2,
    r.1.data.length * Fintype.card (L ⊕ E)⟩

def compute (C : KernelBound) (lab : Fin (Fintype.card (L ⊕ E)) ≃ (L ⊕ E))
    (P : L → Finset E) (s : Sep (L ⊕ E) E) (d u b : ℕ) (z : L → ℤ) :
    Choice L :=
  let x := start P d z
  emit (direct C lab (augmented P) s (precision u (b+3)) (dim (L ⊕ E)) x) x

/-- Semantics of the actual list with its computed integer denominator. -/
structure Represents (Q : Choice L) {u t : ℕ} (K : ChoiceList L u t) : Prop where
  den : K.den = Q.denom
  idx : ∃ φ : K.list.ι ≃ Fin Q.entries.length,
    ∀ i, K.list.out i = Q.entries[(φ i).val].1 ∧
      K.list.mass i = (Q.entries[(φ i).val].2:ℝ) / Q.denom
  positive : ∀ a ∈ Q.entries, 0 < a.2

structure CorrectChoice (C : KernelBound) (P : L → Finset E) (y : L → ℝ) (u b : ℕ) (Q : Choice L) : Prop where
  length : Q.entries.length ≤ u
  den : 0 < Q.denom ∧ Q.denom ≤ 2^(b+3+u*u)
  tests : Q.tests ≤ calls C (L ⊕ E) E (precision u (b+3))
  solves : Q.solves ≤ u*u
  witness : ∃ K : ChoiceList L u (b+3+u*u), Represents Q K ∧
    (∀ l, K.list.prob (fun S => l ∈ S) ≤ y l) ∧
    ∀ e, response (Local.load P y e) ≤ K.list.prob (fun S => Hits P S e)

theorem compute_spec (C : KernelBound) (lab : Fin (Fintype.card (L ⊕ E)) ≃ (L ⊕ E))
    {d u b : ℕ} (hd : 0 < d) (hb : d ≤ 2^b)
    {y : L → ℝ} (hy : ∀ l, 0 ≤ y l)
    {z : L → ℤ} (hz : ∀ l, (z l : ℝ) = d * y l)
    (hi : OddIntegral (augment P)) {s : Sep (L ⊕ E) E} (hs : IsSep (augment P) s)
    (hu : 1 + Fintype.card L + Fintype.card E ≤ u) :
    CorrectChoice C P y u b (compute C lab P s d u b z) := by
  let x := start P d z
  let r := direct C lab (augmented P) s (precision u (b+3)) (dim (L ⊕ E)) x
  have he : Fintype.card E ≤ Fintype.card (L ⊕ E) := by rw [Fintype.card_sum]; omega
  have hu' : dim (L ⊕ E) ≤ u := by unfold dim; rw [Fintype.card_sum]; omega
  have h0 : 0 < x none := by simp [x,start,hd]
  have hb' : (x none).toNat ≤ 2^(b+3) := by
    rw [Int.toNat_le]
    simp only [x,start,pow_add,Int.natCast_mul]
    have hh : (d:ℤ) ≤ ↑((2:ℕ)^b) := by exact_mod_cast hb
    norm_num
    push_cast at hh
    omega
  obtain ⟨hr,hh,_,ht⟩ := direct_full C lab hi hs he hu' hb' (start_cone hd hy hz hi)
  have hsize : r.1.data.length ≤ u := hr.size.trans hu'
  have hg (i : L ⊕ E) : real x (some i) / real x none ≤ complete P y i := by
    rw [show real x _ = _ from start_spec hd hy hz i]
    have ha : real x none = 6*(d:ℝ) := by simp [x,start,real]
    rw [ha,mul_div_cancel_left₀ _ (by positivity : 6*(d:ℝ) ≠ 0)]
    exact min_le_right _ _
  obtain ⟨hc,hm,hgrid⟩ := hr.law_spec h0
  obtain ⟨hp,hq⟩ := project_cover P y _ hc (fun i => (hm i).le.trans (hg i))
  have hbits : Output.den r.1 x ≤ 2^(b+3+u*u) := by
    rw [Output.den,Int.toNat_le]
    exact_mod_cast hh
  let K : ChoiceList L u (b+3+u*u) :=
    ⟨(hr.law h0).map project,by change Fintype.card (Fin r.1.data.length) ≤ u; rwa [Fintype.card_fin],
      Output.den r.1 x,(hr.scalar h0).1,hbits,hgrid⟩
  change CorrectChoice C P y u b (emit r x)
  refine ⟨?_,⟨(hr.scalar h0).1,hbits⟩,ht,?_,K,⟨rfl,?_,?_⟩,hp,hq⟩
  · simp only [emit,List.length_map,hsize]
  · exact Nat.mul_le_mul hsize ((Nat.le_succ _).trans hu')
  · let φ : Fin r.1.data.length ≃ Fin (emit r x).entries.length :=
      finCongr (by simp [emit])
    refine ⟨φ,?_⟩
    intro i
    change Fin r.1.data.length at i
    change project r.1.data[i.val].1 = _ ∧ (r.1.data[i.val].2:ℝ) / _ = _
    simp [emit,φ,forget_eq]
    exact ⟨rfl,rfl⟩
  · intro a ha
    obtain ⟨t,ht',rfl⟩ := List.mem_map.mp ha
    exact (hr.valid _ ht').1

end WTAP.Time.Decomp

#print axioms WTAP.Time.Decomp.compute_spec
