module

public import Uniform.Frontier.SharingRanks
public import Uniform.Frontier.MarksOutput

@[expose] public section

/-!
The mark subroutine reads the actual old law. The local problem it
receives has one row per fresh piece, in exactly the order used for
the conditional purchases.
-/
namespace WTAP.Frontier.Sharing
open WTAP.Time Trimming Turing.MultiTapeTM

def tickets := Marks.output ∘ input

theorem tickets_time : ComputableInPolyTime tickets jobEnc (encList Marks.taggedEnc) :=
  Marks.output_time.comp input_time

noncomputable section
variable (I : Input) (v : Raw.Vertices I) {D : Law (RealPiece I)} {t : Compress.Table}
  (u : Codec.View (realOrder I) D t) (d : ℕ)

def profile (a : Count I v) := Profiles.chosen I (piece I v a) false

def weight (_u : Codec.View (realOrder I) D t) (d : ℕ) (i : Fin D.support.card) :=
  Codec.numerator d (t.2.getD i.val 0)

theorem weight_eq (hd : Codec.common t.2 ∣ d) (i : Fin D.support.card) :
    (d : ℝ) * D.p (u.order i).val = (weight I u d i : ℝ) := by
  let q := t.2.getD i.val 0
  have hq : q ∈ t.2 := by
    rw [show q = _ from List.getD_eq_getElem t.2 0 (i.isLt.trans_eq u.len.symm)]
    exact List.getElem_mem _
  have eq := Codec.numerator_eq (u.positive q hq).le ((Codec.common_dvd t.2 d).mp hd q hq)
  have he := congrArg (fun r : ℚ => (r : ℝ)) eq
  simpa only [Rat.cast_mul,Rat.cast_natCast,q,u.weight,weight] using he

theorem weight_total (hd : Codec.common t.2 ∣ d) : ∑ i, weight I u d i = d := by
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_sum]
  simp only [← weight_eq I u d hd,← Finset.mul_sum]
  have h : ∑ i, D.p (u.order i).val = (1 : ℝ) := by
    simpa only [u.weight,u.total,Rat.cast_one] using Codec.sum_weights t.2 u.len
  rw [h,mul_one]

theorem input_spec : input (context I.raw,v.val,d,t) =
    Marks.problem d (weight I u d) (rank I v u false) (rank I v u true) (profile I v) := by
  have he : t.2.map (Codec.numerator d) = List.ofFn (weight I u d) := by
    exact (congrArg (List.map (Codec.numerator d)) (Codec.list_from_get t.2 _ u.len).symm).trans
      List.map_ofFn
  simp only [input,Marks.problem,fresh_spec,he,List.map_ofFn]
  refine Prod.ext rfl (Prod.ext rfl (congrArg List.ofFn ?_))
  funext a
  change request _ (item I (piece I v a)) = _
  simp only [request,item,priority_spec I v u,Profiles.pair_spec,profile]

theorem tickets_spec (hp : 0 < d) (hd : Codec.common t.2 ∣ d) (hb : 24 ∣ d) :
    ∃ q : Count I v → Fin D.support.card → Fin 24 → ℕ,
      (∀ a, Placement.Valid d (weight I u d) (rank I v u false a) (rank I v u true a)
        (profile I v a) (q a)) ∧
      tickets (context I.raw,v.val,d,t) = List.ofFn fun i =>
        Marks.read (weight I u d) q (Marks.order (weight I u d) q i) := by
  rw [tickets,Function.comp_apply,input_spec I v u d]
  exact Marks.output_correct _ _ hp (weight_total I u d hd) hb
    (injective I v u false) (injective I v u true)

#print axioms tickets_time
#print axioms tickets_spec
end
end WTAP.Frontier.Sharing
