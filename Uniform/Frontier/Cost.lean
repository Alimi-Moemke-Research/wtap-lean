module

public import Uniform.Frontier.CostSelection
public import Uniform.Frontier.CostObjective
public import Uniform.Frontier.Counters

@[expose] public section

/-!
For every packed law the selector returns a cheapest positive atom.
For a good WTAP law, this is an augmentation whose cost satisfies the
same factor as the marginal inequalities. No optimality assumption on
the given fractional vector is required.
-/
namespace WTAP.Frontier.Cost
open WTAP.Time WTAP.Time.Selection.Rational Finset

variable {n : ℕ} {a : Tape}

theorem score_eq (c : Fin n → ℚ) (s : Finset (Fin n)) :
    score (List.ofFn c) (mask (outLab n) s) = ∑ i ∈ s, c i := by
  rw [score,List.length_ofFn,Codec.tabulate (g := fun i : Fin n => if i ∈ s then c i else 0)
    (fun i => by simp only [ScheduleData.mask_mem,Raw.tab_get]),List.sum_ofFn,
    sum_ite_mem,univ_inter]

theorem candidates {D : Law (Fin n)} {d : ℕ}
    (p : Packed (outLab n) D d a) (k : Tape) :
    k ∈ (Codec.read n a).1 ↔ ∃ s, 0 < D.p s ∧ k = mask (outLab n) s := by
  have hv := Codec.read_view p
  rw [Fintype.card_fin] at hv
  obtain ⟨v⟩ := hv
  have he := v.keys
  rw [he,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,Codec.mem_support.mp (v.order i).property,rfl⟩
  · rintro ⟨s,hp,rfl⟩
    obtain ⟨i,hi⟩ := v.order.surjective ⟨s,Codec.mem_support.mpr hp⟩
    exact ⟨i,by rw [hi]⟩

theorem select_optimal {D : Law (Fin n)} {d : ℕ}
    (p : Packed (outLab n) D d a) (c : Fin n → ℚ) (hc : ∀ i, 0 ≤ c i) :
    ∃ s, 0 < D.p s ∧ select (unary n ++ encode c ++ a) = mask (outLab n) s ∧
      ∀ t, 0 < D.p t → (∑ i ∈ s, c i) ≤ ∑ i ∈ t, c i := by
  obtain ⟨t,ht,_⟩ := D.some_le_mean (fun _ => 0)
  have hm := (candidates p _).mpr ⟨t,ht,rfl⟩
  obtain ⟨hk,hl⟩ := cheapest_spec (List.ofFn c) _ (List.length_pos_of_mem hm)
  obtain ⟨s,hs,he⟩ := (candidates p _).mp hk
  refine ⟨s,hs,?_,?_⟩
  · simp only [select,Function.comp_apply,fields,List.append_assoc,Codec.count_unary,Codec.rest_unary,pick,costs_read c hc,he]
  · intro u hu
    have le := hl _ ((candidates p _).mpr ⟨u,hu,rfl⟩)
    rwa [he,score_eq,score_eq] at le

def Solution (I : Input) (β : ℝ) (c : Fin I.l → ℚ) (y : Tape) : Prop :=
  ∃ S, y = mask (outLab I.l) S ∧ Undirected.Augments I.T I.ends S ∧
    (∑ j ∈ S, (c j : ℝ)) ≤ β * ∑ j, (c j : ℝ) * (I.r j : ℝ)

theorem select_spec {I : Input} {β : ℝ} (h : Good I β a)
    (c : Fin I.l → ℚ) (hc : ∀ i, 0 ≤ c i) :
    Solution I β c (select (unary I.l ++ encode c ++ a)) := by
  obtain ⟨D,d,p,_,ha,hb⟩ := h
  obtain ⟨s,hs,he,hl⟩ := select_optimal p c hc
  refine ⟨s,he,ha s hs,?_⟩
  obtain ⟨t,ht,hm⟩ := D.some_le_mean (fun S => ∑ i ∈ S, (c i : ℝ))
  have hst : (∑ i ∈ s, (c i : ℝ)) ≤ ∑ i ∈ t, (c i : ℝ) := by
    exact_mod_cast hl t ht
  refine hst.trans (hm.trans ?_)
  rw [D.cost_identity,mul_sum]
  exact sum_le_sum fun i _ =>
    (mul_le_mul_of_nonneg_left (hb i) (Rat.cast_nonneg.mpr (hc i))).trans_eq
      (mul_left_comm _ _ _)

#print axioms select_optimal
#print axioms select_spec
end WTAP.Frontier.Cost
