module

public import Uniform.Frontier.SeparatorCapacity
public import Uniform.Frontier.SeparatorProgram

@[expose] public section

/-! Exact correspondence for the explicit box and cover tests. -/
namespace WTAP.Frontier.Separator
open WTAP.Time WTAP.Time.Decomp

variable {E L : Type} {n : ℕ} [LinearOrder E] [Fintype L] [DecidableEq L]
    (P : L → Finset E) (U : E → E → ℤ)
    (lab : Fin (Fintype.card L) ≃ L) (ed : Fin n ≃ E)

theorem mass_spec : mass (Fintype.card L) = row P lab (.inl none) := by
  refine Prod.ext rfl (Codec.tabulate ?_)
  intro i
  simp [signed,coeffD]

theorem lower_spec (i : Fin (Fintype.card L)) :
    lower (Fintype.card L) i.val = row P lab (.inl (some (lab i))) := by
  refine Prod.ext rfl (Codec.tabulate ?_)
  intro j
  simp [signed,coeffD,← Fin.ext_iff]

theorem upper_spec (i : Fin (Fintype.card L)) :
    upper (Fintype.card L) i.val = row P lab (.inr (.inl (lab i))) := by
  refine Prod.ext rfl (Codec.tabulate ?_)
  intro j
  simp [signed,coeffD,← Fin.ext_iff]
  split <;> simp

theorem cover_spec (i : Fin n) :
    cover (encode P U lab ed).2.1 i.val = row P lab (.inr (.inr (.inl (ed i)))) := by
  apply Prod.ext
  · simp [cover,row,evalZ]
  · simp only [cover,encode,List.map_ofFn,row,Function.comp_def]
    congr 1
    funext j
    simp [Flow.mask,signed,coeffD]

def ordinary : List (Row L E) :=
  .inl none :: ((List.ofFn fun i => Sum.inl (some (lab i))) ++
    (List.ofFn fun i => Sum.inr (.inl (lab i))) ++
    (List.ofFn fun i => Sum.inr (.inr (.inl (ed i)))))

theorem direct_spec :
    direct (encode P U lab ed) = (ordinary lab ed).map (fun r => row P lab r) := by
  simp only [direct,ordinary,List.map_cons,List.map_append,List.map_ofFn,Function.comp_def]
  have hm : (encode P U lab ed).2.1.length = Fintype.card L := List.length_ofFn
  rw [hm,mass_spec P lab]
  congr 2
  · congr 1
    · exact Codec.tabulate (lower_spec P lab)
    · exact Codec.tabulate (upper_spec P lab)
  · exact Codec.tabulate (cover_spec P U lab ed)

variable (x : Data L)

theorem screen_none (h : screen (encode P U lab ed,vec lab x) = none) : Regular P x := by
  rw [screen,direct_spec,List.find?_eq_none] at h
  have hh (r : Row L E) (hr : r ∈ ordinary lab ed) : 0 ≤ evalZ P x r := by
    have H := h _ (List.mem_map_of_mem hr)
    simpa [Active.dot_spec] using H
  constructor
  · rintro (_|l)
    · exact hh (.inl none) (by simp [ordinary])
    · obtain ⟨i,rfl⟩ := lab.surjective l
      exact hh (.inl (some (lab i))) (by simp [ordinary])
  · intro l
    obtain ⟨i,rfl⟩ := lab.surjective l
    exact hh (.inr (.inl (lab i))) (by simp [ordinary])
  · intro e
    obtain ⟨i,rfl⟩ := ed.surjective e
    exact hh (.inr (.inr (.inl (ed i)))) (by simp [ordinary])

theorem screen_some {v : Vector} (h : screen (encode P U lab ed,vec lab x) = some v) :
    ∃ r, v = row P lab r ∧ evalZ P x r < 0 := by
  rw [screen,direct_spec] at h
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  refine ⟨r,rfl,?_⟩
  simpa [Active.dot_spec] using List.find?_some h

#print axioms screen_none
#print axioms screen_some
end WTAP.Frontier.Separator
