module

public import Uniform.Frontier.PurchaseRun
public import Uniform.Frontier.PurchaseBill

@[expose] public section

/-!
The bit-level solver contract uses the conditional coordinates supplied
by the actual visit. Reindexing the returned list by the local law gives
an expectation identity even when several rows encode the same mask.
-/
noncomputable section
namespace WTAP.Frontier.Purchase
open WTAP.Time Trimming Finset

def Solves (s : Solver) : Prop :=
  ∀ (I : Input) (v : Raw.Vertices I) (m : Offer.MarksAt I v),
    ∃ (C : Active.KernelBound) (Q : Decomp.Choice (Sharing.Count I v)),
      s (Offer.semantic I v m) = code Q ∧
      Decomp.CorrectChoice C (Offer.path I v) (Offer.budget I v m)
        (Offer.dimension I v) (Offer.scale I).size Q

theorem sum_entries {X : Type} (l : List X) (f : X → ℝ) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  calc
    _ = ((List.ofFn l.get).map f).sum := by rw [List.ofFn_get]
    _ = _ := by rw [List.map_ofFn,List.sum_ofFn]; rfl

theorem eval_code {p u b : ℕ} (z : Sharing.Job) (c : Marks.Tagged)
    {Q : Decomp.Choice (Fin p)} {K : Algorithm.ChoiceList (Fin p) u b}
    (h : Decomp.Represents Q K) (φ : Tape → ℝ) :
    evalRows (block z c (code Q)) φ =
      Placement.mass z.2.2.1 c.2.1 * K.list.avg
        (fun S => φ (expanded z c (mask (outLab p) S))) := by
  obtain ⟨e,he⟩ := h.idx
  simp only [evalRows,block,code,List.map_map,Function.comp_def]
  rw [sum_entries,← Equiv.sum_comp e,Local.Law.avg,mul_sum]
  apply sum_congr rfl
  intro i _
  obtain ⟨hout,hwt⟩ := he i
  simp only [hout,hwt,List.get_eq_getElem,fraction,Placement.mass,
    Rat.cast_mul,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,mul_assoc]

theorem eval_batch (s : Solver) (z : Sharing.Job) (l : List Marks.Tagged) (φ : Tape → ℝ) :
    evalRows (batch s z l) φ =
      (l.map fun c => evalRows (block z c (answer s z c)) φ).sum := by
  induction l with
  | nil => simp [evalRows,batch]
  | cons c cs ih =>
    simp only [batch,List.flatMap_cons,evalRows,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]

variable {s : Solver} (hs : Solves s) (I : Input) (v : Raw.Vertices I)
    (d : ℕ) (t : Compress.Table)

include hs in
theorem local_result (c : Marks.Tagged) (m : Offer.MarksAt I v)
    (hc : c.2.2 = List.ofFn fun a => (m a).val) :
    let z : Sharing.Job := (context I.raw,v.val,d,t)
    let r := answer s z c
    (r.2.length ≤ width z.1 ∧ 0 < r.1 ∧ r.1 ≤ 2 ^ bits z.1) ∧
    ∃ K : Local.Law (Finset (Sharing.Count I v)),
      JointBuy.LocalSpec (Sharing.freshOrder I v) m K ∧
      ∀ φ : Tape → ℝ, evalRows (block z c r) φ =
        Placement.mass d c.2.1 * K.avg
          (fun S => φ (expanded z c (mask (outLab _) S))) := by
  obtain ⟨C,Q,hq,hw⟩ := hs I v m
  obtain ⟨K,hk,hsp⟩ := Offer.localSpec I v m hw
  dsimp only [answer]
  rw [Offer.query_spec I v c m hc,hq]
  refine ⟨⟨?_,hw.den.1,hw.den.2.trans (Nat.pow_le_pow_right (by decide) (bits_bound I v))⟩,
    K.list,hsp,eval_code _ c hk⟩
  rw [code,List.length_map]
  exact hw.length.trans (width_bound I v)

#print axioms local_result
#print axioms eval_batch
end WTAP.Frontier.Purchase
end
