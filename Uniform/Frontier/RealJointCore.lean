module

public import Uniform.Frontier.RealOptions
public import Uniform.Frontier.RealBranch
public import Uniform.Frontier.RealBranchStrong
public import Uniform.Frontier.RealOddCore

@[expose] public section


/-!
Shared purchases at one time. The labels here are already the trimmed
portions. The subtype of fresh labels carries the local incidence matrix.
-/

noncomputable section
namespace WTAP.Joint
open Finset
open scoped Classical

variable {E L B : Type} [Fintype L] {n : ℕ}

abbrev Fresh (birth : L → Fin n) (v : Fin n) := {l // birth l = v}

def allow (birth : L → Fin n) (i : ℕ) :=
  univ.filter (fun l => (birth l).val < i)

def J (birth : L → Fin n) (x : L → ℝ) (g : ℝ) (i : ℕ) (l : L) :=
  if (birth l).val = i then g * x l else 0

def mass (kept : E → L → Prop) (x : L → ℝ) (birth : L → Fin n) (v : Fin n)
    (e : E) (i : Fresh birth v) := if kept e i.val then x i.val else 0

def paths (path : L → Finset E) (birth : L → Fin n) (v : Fin n) (i : Fresh birth v) :=
  path i.val


/-- The subtyped sum in the shared step is exactly the birth term of
the trimmed counter. -/
theorem sum_mass (kept : E → L → Prop) (x : L → ℝ) (birth : L → Fin n) (v : Fin n)
    (e : E) :
    (∑ l, if (birth l).val = v.val then (if kept e l then x l else 0) else 0) =
      ∑ i, mass kept x birth v e i := by
  rw [← sum_filter]
  exact sum_subtype (p := fun l => birth l = v) _
    (by intro l; simp [Fin.val_inj]) (fun l => if kept e l then x l else 0)

theorem allow_succ (birth : L → Fin n) (v : Fin n) :
    allow birth (v.val + 1) =
      allow birth v.val ∪ univ.image (fun i : Fresh birth v => i.val) := by
  ext l
  simp only [allow, mem_filter, mem_univ, true_and, mem_union, mem_image]
  constructor
  · intro h
    rcases (Nat.lt_succ_iff.mp h).eq_or_lt with he|hl
    · exact Or.inr ⟨⟨l, Fin.ext he⟩, rfl⟩
    · exact Or.inl hl
  · rintro (hl|⟨i,rfl⟩)
    · exact hl.trans (Nat.lt_succ_self _)
    · rw [i.property]
      exact Nat.lt_succ_self _

theorem cost (birth : L → Fin n) (x : L → ℝ) (g : ℝ) (v : Fin n) (l : L) :
    ∑ i ∈ univ.filter (fun i : Fresh birth v => i.val = l), g * x i.val =
      J birth x g v.val l := by
  unfold J
  by_cases he : birth l = v
  · let i : Fresh birth v := ⟨l, he⟩
    have hh : univ.filter (fun t : Fresh birth v => t.val = l) = {i} := by
      ext t
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => Subtype.ext h, fun h => h ▸ (rfl : i.val = l)⟩
    rw [hh, sum_singleton, he, ite_eq_left rfl]
  · have hh : univ.filter (fun t : Fresh birth v => t.val = l) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      exact he ((congrArg birth (mem_filter.mp ht).2.symm).trans t.property)
    rw [hh, sum_empty, ite_eq_right (fun h => he (Fin.ext h))]

omit [Fintype L] in
theorem mass_nonneg {kept : E → L → Prop} {x : L → ℝ} {birth : L → Fin n}
    {v : Fin n} (hx : ∀ l, 0 ≤ x l) (e : E) (i : Fresh birth v) :
    0 ≤ mass kept x birth v e i := by
  unfold mass
  split <;> first | exact hx _ | exact le_rfl

omit [Fintype L] in
theorem mass_le {kept : E → L → Prop} {x : L → ℝ} {birth : L → Fin n}
    {path : L → Finset E} {v : Fin n} (hx : ∀ l, 0 ≤ x l)
    (hkept : ∀ e l, kept e l → e ∈ path l)
    (e : E) (i : Fresh birth v) :
    mass kept x birth v e i ≤ if e ∈ paths path birth v i then x i.val else 0 := by
  by_cases h : kept e i.val
  · simp [mass, paths, h, hkept e _ h]
  · simp only [mass, ite_eq_right h]
    split <;> first | exact hx _ | exact le_rfl

omit [Fintype L] in
theorem kept_of_mass {kept : E → L → Prop} {x : L → ℝ} {birth : L → Fin n}
    {v : Fin n} {e : E} {i : Fresh birth v}
    (h : 0 < mass kept x birth v e i) : kept e i.val := by
  by_contra hn
  simp [mass, hn] at h

private theorem gain_nonneg (row : Branch.Row) {a : ℝ} (ha : 0 ≤ a) (d : ℝ) :
    0 ≤ Cert.gain (Branch.w row) a d := by
  unfold Cert.gain
  refine sum_nonneg fun j hj => mul_nonneg ?_ ?_
  · exact le_min (by norm_num) (le_max_left _ _)
  · exact Local.response_nonneg (mul_nonneg ha (Branch.height row j (mem_range.mp hj)).1)

theorem min_gain (s : Strong.Side) (row : Branch.Row)
    (hw : ∃ j, s.w j = Branch.w row) {a : ℝ} (ha : 0 ≤ a) (d : ℝ) :
    max (s.G a d) 0 ≤ Cert.gain (Branch.w row) a d := by
  refine max_le ?_ (gain_nonneg row ha d)
  obtain ⟨j,hj⟩ := hw
  rw [← hj]
  cases j
  · exact min_le_left _ _
  · exact min_le_right _ _

end WTAP.Joint

namespace WTAP.Geometry

open Finset Price
open scoped Classical

variable {n : ℕ} {E L C : Type} [Fintype E] {D : Tree (Fin n) E}
    (A : Arms D L)

variable [Fintype L] {k : L → ℕ} {x : L → ℝ}

/-- The old labels at a shared draw have nested incidence on every fresh
arm. The schedule options use the same property after the draw. -/
theorem nested_old (v : Fin n) (i : Joint.Fresh A.birth v) (j : Bool) :
    Nested (path A) (Joint.allow A.birth v.val) (fullArm A i.val j) := by
  have hn := nested A (seg := fullArm A i.val j) v i.val j (by
    intro e he
    have hu := (mem_filter.mp he).2
    exact ⟨hu, i.property ▸ ((used_iff A _ _ _).mp hu).1⟩)
  have hs : Joint.allow A.birth v.val ⊆ univ.filter (fun l => A.birth l ≤ v) := by
    intro l hl
    exact mem_filter.mpr ⟨mem_univ _, Nat.le_of_lt (mem_filter.mp hl).2⟩
  intro e he f hf
  exact (hn e he f hf).imp (fun h l hl => h l (hs hl)) (fun h l hl => h l (hs hl))

theorem birth_sum (h : Cut (path A) x) (hk : Function.Injective k) (v : Fin n) (e : E) :
    (counts A h hk e).a v.val =
      ∑ i, Joint.mass Trim.retained Trim.size (arms A k x).birth v e i :=
  Joint.sum_mass Trim.retained Trim.size (arms A k x).birth v e

#print axioms nested_old
#print axioms birth_sum
end WTAP.Geometry
