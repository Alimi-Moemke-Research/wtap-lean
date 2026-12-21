module

public import Uniform.Frontier.ActiveVector

@[expose] public section

/-! Locating a blocking row in the two directions of an active-face search. -/
namespace WTAP.Frontier.Active
open WTAP.Time Decomp Separator Turing.MultiTapeTM ComputableInPolyTime

def passes (run : Oracle) (I : Separator.Input) (x v : Point) (M k : ℕ) :=
  (run (I,linear x v ((M:ℤ)^2) k)).isNone

def ray (run : Oracle) (I : Separator.Input) (x v : Point) (M f : ℕ) : Point :=
  let c := Decomp.bisect (passes run I x v M) f 0 (M^2 * x.1.toNat + 1)
  (run (I,linear x v ((M:ℤ)^2) (c.1+1:ℕ))).getD (1,List.replicate x.2.length 0)

def jump (run : Oracle) (I : Separator.Input) (x v : Point) (M f : ℕ) : Point × Point :=
  let plus := run (I,linear x v M 1)
  let minus := run (I,linear x v M (-1))
  if plus.isSome then (x,plus.getD x)
  else if minus.isSome then (x,minus.getD x)
  else
    let r := ray run I x v M f
    (linear x v (dot v r) (dot x r),r)

variable {E L : Type} [Fintype L] [Fintype E] [DecidableEq E] [DecidableEq L]
  (P : L → Finset E) (lab : Fin (Fintype.card L) ≃ L)

def Tracks (run : Oracle) (I : Separator.Input) (s : Decomp.Sep L E) : Prop :=
  ∀ x, run (I,Separator.vec lab x) = (s x).map (fun r => Separator.row P lab r)

omit [Fintype E] in
theorem total_spec (x : Decomp.Data L) :
    ((1 : ℤ),List.replicate (Separator.vec lab x).2.length (0 : ℤ)) =
      Separator.row P lab (total L E) := by
  simp [Separator.vec,Separator.row,total,evalZ,signed,coeffD,List.ofFn_const]

variable {P lab} {run : Oracle} {I : Separator.Input} {s : Decomp.Sep L E}
  (hr : Tracks P lab run I s) (x v : Decomp.Data L) (M f : ℕ)

include hr
omit [Fintype E] in
theorem passes_spec : passes run I (Separator.vec lab x) (Separator.vec lab v) M =
    fun k : ℕ => (s (Decomp.next x v ((M:ℤ)^2) k)).isNone := by
  funext k
  rw [passes,linear_spec,hr _]
  simp

omit [Fintype E] in
theorem ray_spec :
    ray run I (Separator.vec lab x) (Separator.vec lab v) M f =
    let c := Decomp.bisect (fun k : ℕ => (s (Decomp.next x v ((M:ℤ)^2) k)).isNone)
      f 0 (M^2 * (x none).toNat + 1)
    Separator.row P lab ((s (Decomp.next x v ((M:ℤ)^2) (c.1+1:ℕ))).getD (total L E)) := by
  simp only [ray,passes_spec hr,linear_spec,hr _,total_spec P lab]
  have go (q : Option (Row L E)) : (q.map (fun r => Separator.row P lab r)).getD
      (Separator.row P lab (total L E)) = Separator.row P lab (q.getD (total L E)) := by
    cases q <;> rfl
  exact go _

theorem jump_spec (C : KernelBound) :
    jump run I (Separator.vec lab x) (Separator.vec lab v) (capD C L E) f =
    let m := hop C P s x v f
    (Separator.vec lab m.y,Separator.row P lab m.r) := by
  simp only [jump,linear_spec,hr _]
  cases h₁ : s (Decomp.next x v (capD C L E) 1) with
  | some _ => simp [hop,h₁]
  | none =>
    cases h₂ : s (Decomp.next x v (capD C L E) (-1)) with
    | some _ => simp [hop,h₁,h₂]
    | none =>
      simp [hop,h₁,h₂,shoot,topD,ray_spec hr,dot_spec]
      exact ⟨rfl,rfl⟩

#print axioms jump_spec
end WTAP.Frontier.Active
