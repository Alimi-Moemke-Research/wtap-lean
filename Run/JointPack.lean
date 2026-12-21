module

public import Run.JointSpec
public import Run.RowsCore
public import Uniform.Frontier.Offer

@[expose] public section

/-!
Input to the joint offer LP. The order of the atoms comes from the
incoming table. The budget of a fresh piece is 79553131 times its
width in the trimming grid, rescaled to the grid of this visit.
-/
namespace WTAP.Frontier.Coupling
open WTAP.Time Trimming Turing.MultiTapeTM ComputableInPolyTime

def issue (z : Sharing.Job) (cs : List ℕ) (flags : List Tape) : JointLP.Data :=
  let d := z.2.2.1
  let k := d / (100000000 * z.1.2.1)
  let a := z.2.2.2.2.map (Codec.numerator d)
  let b := (Sharing.fresh z.1 z.2.1).map fun r => k * 79553131 * r.1.2.1
  (d,a,b,cs,Offer.incidence (z.1,z.2.1),flags)

abbrev issueEnc := encProd Sharing.jobEnc (encProd (encList encNat) Compress.keysEnc)

theorem issue_time : ComputableInPolyTime
    (fun z : Sharing.Job × List ℕ × List Tape => issue z.1 z.2.1 z.2.2)
    issueEnc JointLP.dataEnc := by
  have z := fst Sharing.jobEnc (encProd (encList encNat) Compress.keysEnc)
  have tail := snd Sharing.jobEnc (encProd (encList encNat) Compress.keysEnc)
  have d := z.snd'.snd'.fst'
  have k := binary_div' d (binary_mul' (const 100000000) z.fst'.snd'.fst')
  have a := mapWithInput (f := fun z => Codec.numerator z.1.2.2.1)
    z.snd'.snd'.snd'.snd' (Codec.numerator_time (d.comp (fst _ _)) (snd _ _))
  have p := z.fst'.prod z.snd'.fst'
  have b := mapWithInput (f := fun (x : Sharing.Job × List ℕ × List Tape) (r : Sharing.Item) =>
      x.1.2.2.1 / (100000000 * x.1.1.2.1) * 79553131 * r.1.2.1)
    (Sharing.fresh_time.comp p)
    (binary_mul' ((binary_mul' k (const 79553131)).comp (fst issueEnc Sharing.itemEnc))
      (snd issueEnc Sharing.itemEnc).fst'.snd'.fst')
  exact d.prod (a.prod (b.prod (tail.fst'.prod ((Offer.incidence_time.comp p).prod tail.snd'))))

theorem issue_spec (I : Input) (v : Raw.Vertices I) {D : Law (RealPiece I)} {t : Compress.Table}
    (u : Codec.View (realOrder I) D t) (d : ℕ) (_hd : 0 < d) (_hc : Codec.common t.2 ∣ d)
    (h : 100000000 * (table I).D ∣ d) (c : Fin I.e → ℕ)
    (M : Fin D.support.card → Finset (Fin I.e)) :
    ∃ b, issue (context I.raw,v.val,d,t) (List.ofFn c)
        (List.ofFn fun i => Flow.mask (Equiv.refl _) (M i)) =
          JointLP.pack d (Sharing.weight I u d) b c (Offer.path I v) M ∧
        ∀ l, (d:ℝ)*(RowCalc.g * Trim.size (Sharing.piece I v l)) = b l := by
  let k := d / (100000000 * (table I).D)
  let b := fun l => k * 79553131 * (Events.row I (Sharing.piece I v l)).2.1
  have ha : t.2.map (Codec.numerator d) = List.ofFn (Sharing.weight I u d) :=
    (congrArg (List.map (Codec.numerator d)) (Codec.list_from_get t.2 _ u.len).symm).trans
      List.map_ofFn
  refine ⟨b,?_,?_⟩
  · simp only [issue,JointLP.pack,ha,Offer.incidence_spec,Sharing.fresh_spec,List.map_ofFn,
      Selection.grid]
    rfl
  · intro l
    have hr : ((table I).D:ℝ) * Trim.size (Sharing.piece I v l) =
        (Events.row I (Sharing.piece I v l)).2.1 := (realRow I _).2.2
    have hk : (100000000:ℝ) * (table I).D * k = d := by
      exact_mod_cast Nat.mul_div_cancel' h
    dsimp only [b,RowCalc.g]
    rw [Nat.cast_mul,Nat.cast_mul,← hr,← hk]
    norm_num
    ring

#print axioms issue_time
#print axioms issue_spec
end WTAP.Frontier.Coupling
