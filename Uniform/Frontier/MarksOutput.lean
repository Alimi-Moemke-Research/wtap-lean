module

public import Uniform.Frontier.MarksPlacement
public import Uniform.Frontier.MarksGain

@[expose] public section

/-!
Expose the cells in a single list, each tagged with the unary index of
its old atom. The addresses are a bijection even when several records
happen to contain identical data.
-/
namespace WTAP.Frontier.Marks
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Tagged := ℕ × Cell
abbrev taggedEnc := encProd encUnary cellEnc

def collect (rs : List (List Cell)) : List Tagged :=
  (List.range rs.length).flatMap fun i => (rs.getD i []).map (Prod.mk i)

def output := collect ∘ program

theorem collect_time : ComputableInPolyTime collect (encList (encList cellEnc))
    (encList taggedEnc) := by
  have t := fst (encList (encList cellEnc)) encUnary
  have i := snd (encList (encList cellEnc)) encUnary
  exact flatMapWithInput (f := fun rs j => (rs.getD j []).map (Prod.mk j))
    (range.comp (length_list (encList cellEnc)))
    (mapWithInput (f := fun z c => (z.2,c)) (listGetDWithInput t i [])
      ((i.comp (fst _ _)).prod (snd _ _)))

theorem output_time : ComputableInPolyTime output problemEnc (encList taggedEnc) :=
  collect_time.comp program_time

private def enumeration {n : ℕ} (size : Fin n → ℕ) : List (Σ i, Fin (size i)) :=
  (List.finRange n).flatMap fun i => (List.finRange (size i)).map (Sigma.mk i)

private theorem listed {n : ℕ} (size : Fin n → ℕ) :
    (enumeration size).Nodup ∧ ∀ i, i ∈ enumeration size := by
  constructor
  · rw [enumeration,List.nodup_flatMap]
    constructor
    · intro i _
      exact (List.nodup_finRange _).map fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
    · apply (List.nodup_finRange n).imp
      intro i j h x hx hy
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,he⟩ := List.mem_map.mp hy
      exact h (congrArg Sigma.fst he.symm)
  · rintro ⟨i,j⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,
      List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩

private theorem label {X : Type} [Fintype X] (xs : List X)
    (hx : xs.Nodup ∧ ∀ x, x ∈ xs) :
    ∃ e : Fin (Fintype.card X) ≃ X, List.ofFn e = xs := by
  let e := Equiv.ofBijective xs.get ⟨List.nodup_iff_injective_get.mp hx.1,
    fun x => List.mem_iff_get.mp (hx.2 x)⟩
  have he : Fintype.card X = xs.length := by rw [← Fintype.card_congr e,Fintype.card_fin]
  refine ⟨(finCongr he).trans e,?_⟩
  apply List.ext_getElem
  · simp [he]
  intro i hi _
  rw [List.getElem_ofFn]
  rfl

variable {n p m : ℕ} (x : Fin n → ℕ) (Q : Fin p → Fin n → Fin m → ℕ)

noncomputable def order : Fin (Fintype.card (Index x Q)) ≃ Index x Q :=
  (label _ (listed fun i => (run (atom x Q i)).length)).choose

def read (i : Index x Q) : Tagged := (i.1.val,(run (atom x Q i.1)).get i.2)

theorem collect_spec : collect (batch (encode x Q)) =
    List.ofFn fun j => read x Q (order x Q j) := by
  have ho : List.ofFn (order x Q) = enumeration fun i => (run (atom x Q i)).length :=
    (label _ (listed fun i => (run (atom x Q i)).length)).choose_spec
  have hn : List.range n = (List.finRange n).map Fin.val := by
    rw [← List.ofFn_eq_map]
    simpa using (Codec.tabulate (n := n) (f := id) (g := Fin.val) (fun _ => rfl))
  rw [collect,batch_spec,List.length_ofFn,hn,List.flatMap_map]
  change _ = List.ofFn (read x Q ∘ order x Q)
  rw [← List.map_ofFn,ho,enumeration,List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  rw [Raw.tab_get,List.map_map]
  let xs := run (atom x Q i)
  change xs.map (Prod.mk i.val) = (List.finRange xs.length).map (Prod.mk i.val ∘ xs.get)
  rw [← List.ofFn_eq_map,← List.map_ofFn,List.ofFn_get]

theorem output_correct {d : ℕ} {k l : Fin p → Fin n → ℕ} (t : Fin p → Branch.Row)
    (hd : 0 < d) (hx : ∑ i, x i = d) (hdv : 24 ∣ d)
    (hk : ∀ a, Function.Injective (k a)) (hl : ∀ a, Function.Injective (l a)) :
    ∃ q : Fin p → Fin n → Fin 24 → ℕ, (∀ a, Placement.Valid d x (k a) (l a) (t a) (q a)) ∧
      output (problem d x k l t) = List.ofFn fun j => read x q (order x q j) := by
  obtain ⟨q,he,hv⟩ := program_correct d x k l t hd hx hdv hk hl
  exact ⟨q,hv,(congrArg collect he).trans (collect_spec x q)⟩

section
variable {x : Fin n → ℕ} {d : ℕ} {k l : Fin p → Fin n → ℕ} {t : Fin p → Branch.Row}
    {q : Fin p → Fin n → Fin 24 → ℕ} (hd : 0 < d) (hx : ∑ i, x i = d)
    (hv : ∀ a, Placement.Valid d x (k a) (l a) (t a) (q a))

/-- The physical fields in one tagged cell match the finite law. -/
theorem read_spec (i : Index x q) :
    (read x q i).1 = ((law24 hd hx hv).out i).1.val ∧
    Placement.mass d (read x q i).2.1 = (law24 hd hx hv).mass i ∧
    (read x q i).2.2 = List.ofFn (fun a => (((law24 hd hx hv).out i).2 a).val) := by
  refine ⟨rfl,rfl,?_⟩
  have hh : (read x q i).2.2.length = p :=
    (length (List.get_mem (run (atom x q i.1)) i.2)).trans List.length_ofFn
  apply List.ext_getElem
  · rw [hh,List.length_ofFn]
  intro j hj _
  rw [List.getElem_ofFn]
  exact (List.getD_eq_getElem _ 0 hj).symm

end

theorem output_count {d : ℕ} {k l : Fin p → Fin n → ℕ} (t : Fin p → Branch.Row)
    (hd : 0 < d) (hx : ∑ i, x i = d) (hdv : 24 ∣ d)
    (hk : ∀ a, Function.Injective (k a)) (hl : ∀ a, Function.Injective (l a)) :
    (output (problem d x k l t)).length ≤
      (Finset.univ.filter fun i => 0 < x i).card + p*72 := by
  obtain ⟨q,hv,he⟩ := output_correct x t hd hx hdv hk hl
  rw [he,List.length_ofFn]
  exact law24_card hd hx hv

#print axioms read_spec
#print axioms output_count
#print axioms output_time
#print axioms output_correct
end WTAP.Frontier.Marks
