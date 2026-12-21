module

public import Uniform.Frontier.Purchase
public import Uniform.Frontier.RepairGrid
public import Uniform.Frontier.RepairBuy

@[expose] public section

/-!
Collect equal outcomes after a conditional purchase. Filtering is done
after summing all contributions to a key. The semantic hypothesis is an
expectation identity for arbitrary test functions on tapes.
-/
namespace WTAP.Frontier.Purchase
open WTAP.Time Compress Turing.MultiTapeTM ComputableInPolyTime

abbrev Rows := List (Tape × ℚ)
abbrev rowEnc := encProd keyEnc encRat
abbrev rowsEnc := encList rowEnc

def deposit (rs : Rows) (k : Tape) :=
  (rs.map fun r => if r.1 = k then r.2 else 0).sum

def keys (rs : Rows) :=
  (rs.map Prod.fst).dedup.filter fun k => decide (0 < deposit rs k)

def collect (rs : Rows) : Table := (keys rs,(keys rs).map (deposit rs))

theorem deposit_time : ComputableInPolyTime (fun z : Rows × Tape => deposit z.1 z.2)
    (encProd rowsEnc keyEnc) encRat := by
  have r := snd (encProd rowsEnc keyEnc) rowEnc
  have k := (fst (encProd rowsEnc keyEnc) rowEnc).snd'
  simpa only [deposit,Function.comp_def,decide_eq_true_eq] using rat_sum.comp (mapWithInput (f := fun z a => if decide (a.1 = z.2) then a.2 else 0)
    (fst rowsEnc keyEnc) ((r.fst'.decide_eq' k).ite r.snd' (const 0)))

theorem collect_time : ComputableInPolyTime collect rowsEnc tableEnc := by
  have ks := (ComputableInPolyTime.map (fst keyEnc encRat)).dedup
  have p := filterWithInput (test := fun rs k => decide (0 < deposit rs k))
    ks (rat_lt' (const 0) deposit_time)
  exact p.prod (mapWithInput (f := deposit) p deposit_time)

theorem collect_length (rs : Rows) : (collect rs).1.length ≤ rs.length := by
  simpa only [collect,keys,List.length_map] using
    (List.length_filter_le (fun k => decide (0 < deposit rs k)) (rs.map Prod.fst).dedup).trans
      (List.dedup_sublist (l := rs.map Prod.fst)).length_le

theorem collect_grid {d : ℕ} {rs : Rows} (h : ∀ r ∈ rs, Repair.Grid d r.2) :
    OnGrid d (collect rs).2 := by
  intro q hq
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hq
  apply Repair.Grid.sum
  intro a ha
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  split
  · exact h r hr
  · exact Repair.Grid.zero

theorem mem_keys (rs : Rows) (k : Tape) : k ∈ keys rs ↔ 0 < deposit rs k := by
  simp only [keys,List.mem_filter,List.mem_dedup,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  by_contra hn
  have hz : deposit rs k = 0 := by
    apply List.sum_eq_zero
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact ite_eq_right fun e => hn (List.mem_map.mpr ⟨r,hr,e⟩)
  exact h.ne hz.symm

def evalRows (rs : Rows) (φ : Tape → ℝ) :=
  (rs.map fun r => (r.2:ℝ) * φ r.1).sum

theorem point (rs : Rows) (k : Tape) :
    (deposit rs k : ℝ) = evalRows rs (fun a => if a = k then 1 else 0) := by
  induction rs with
  | nil => simp [deposit,evalRows]
  | cons r rs ih =>
    simp only [deposit,evalRows,List.map_cons,List.sum_cons,Rat.cast_add] at ih ⊢
    rw [ih]
    split <;> simp

open Finset
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {lab : Fin (Fintype.card X) ≃ X}
    {D : Law X} {rs : Rows}

theorem collect_view (h : ∀ φ : Tape → ℝ,
    evalRows rs φ = ∑ s, D.p s * φ (mask lab s)) :
    Nonempty (Codec.View lab D (collect rs)) := by
  have exactMass (s : Finset X) : (deposit rs (mask lab s) : ℝ) = D.p s := by
    rw [point,h]
    simp [(Codec.mask_inj lab).eq_iff]
  have present (s : Finset X) : mask lab s ∈ keys rs ↔ s ∈ D.support := by
    rw [mem_keys,Codec.mem_support,← exactMass,Rat.cast_pos]
  have existsLabel (i : Fin (keys rs).length) :
      ∃ s : ↥D.support, mask lab s.val = (keys rs).get i := by
    let k := (keys rs).get i
    have hm : k ∈ keys rs := List.get_mem _ i
    by_contra hn
    have missing (s : Finset X) : mask lab s ≠ k :=
      fun he => hn ⟨⟨s,(present _).mp (he.symm ▸ hm)⟩,he⟩
    have hz : (deposit rs k : ℝ) = 0 := by rw [point,h]; simp [missing]
    exact (Rat.cast_pos (K := ℝ) |>.mpr ((mem_keys rs k).mp hm)).ne hz.symm
  choose p hp using existsLabel
  have bij : Function.Bijective p := by
    constructor
    · have nd : (keys rs).Nodup := (List.nodup_dedup _).filter _
      intro i j he
      apply List.nodup_iff_injective_get.mp nd
      rw [← hp,← hp,he]
    · intro s
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((present s.val).mpr s.property)
      exact ⟨i,Subtype.ext (Codec.mask_inj lab ((hp i).trans hi))⟩
  refine Codec.View.of_order (Equiv.ofBijective p bij) ?_ (by simp [collect]) ?_
  · change keys rs = List.ofFn fun i => mask lab (p i).val
    simp [hp]
  · intro i
    change (((keys rs).map (deposit rs)).getD i.val 0 : ℝ) = D.p (p i).val
    rw [List.getD_eq_getElem _ _ (by simp),List.getElem_map,← exactMass,hp]
    rfl

#print axioms collect_view
#print axioms collect_time
end
end WTAP.Frontier.Purchase
