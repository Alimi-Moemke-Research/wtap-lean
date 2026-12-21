module

public import Uniform.Frontier.Purchase
public import Uniform.Frontier.Offer
public import Uniform.Frontier.HistoryCore

@[expose] public section

/-!
Input-only bounds for the shared purchase. Each fresh piece adds at
most 72 cells to the old support. A local decomposition contributes
at most one term per coordinate and one for the homogeneous scalar.
The denominator charge uses the original portion grid.
-/
namespace WTAP.Frontier.Purchase
open WTAP.Time Trimming Turing.MultiTapeTM ComputableInPolyTime

def width (x : Context) := 1 + x.2.2.length + edges x.1
def cells (x : Context) := width x + x.2.2.length * 72
def bits (x : Context) := (100000 * x.2.1).size + 3 + width x * width x
def n : History.Bill := fun x _ => cells x * width x
def b : History.Bill := fun x _ => cells x * bits x

theorem width_time : ComputableInPolyTime width contextEnc encUnary :=
  unary_add' (unary_add' (const 1) Trace.count_time) (edges_time (id' (encIn := contextEnc)).fst')

theorem cells_time : ComputableInPolyTime cells contextEnc encUnary :=
  unary_add' width_time (unary_mul' Trace.count_time (const 72))

theorem bits_time : ComputableInPolyTime bits contextEnc encUnary := by
  have d := binary_mul' (const 100000) (id' (encIn := contextEnc)).snd'.fst'
  exact unary_add' (unary_add' (binary_size.comp d) (const 3)) (unary_mul' width_time width_time)

theorem n_time : History.Affordable n :=
  (unary_mul' cells_time width_time).comp (fst contextEnc Allocation.preparedEnc)

theorem b_time : History.Affordable b :=
  (unary_mul' cells_time bits_time).comp (fst contextEnc Allocation.preparedEnc)

variable (I : Input) (v : Raw.Vertices I)

theorem fresh_bound : (Sharing.freshList I v).length ≤ Fintype.card (RealPiece I) := by
  exact (List.length_filter_le _ _).trans_eq (show (RealQuery.pieces I).length = _ from
    List.length_ofFn)

theorem width_eq : width (context I.raw) = 1 + Fintype.card (RealPiece I) + I.e := by
  have he : edges (context I.raw).1 = I.e := edges_eq I
  rw [width,Events.count_spec,he]

theorem width_bound : 1 + (Sharing.freshList I v).length + I.e ≤ width (context I.raw) := by
  rw [width_eq]
  exact Nat.add_le_add_right (Nat.add_le_add_left (fresh_bound I v) _) _

theorem bits_bound : (Offer.scale I).size + 3 + Offer.dimension I v * Offer.dimension I v ≤
    bits (context I.raw) := by
  have he : 100000 * (context I.raw).2.1 = Offer.scale I := Offer.grid_spec I v
  rw [bits,he]
  exact Nat.add_le_add_left (Nat.mul_le_mul (width_bound I v) (width_bound I v)) _

theorem cells_bound {D : Law (RealPiece I)} {t : Compress.Table}
    (d : ℕ) (hp : 0 < d) (hd : Codec.common t.2 ∣ d) (hvd : 24 ∣ d)
    (u : Codec.View (realOrder I) D t)
    (hs : D.support.card ≤ 1 + Fintype.card (RealPiece I) + I.e) :
    (Sharing.tickets (context I.raw,v.val,d,t)).length ≤ cells (context I.raw) := by
  obtain ⟨q,hv,he⟩ := Sharing.tickets_spec I v u d hp hd hvd
  rw [he,List.length_ofFn,cells,width_eq,Events.count_spec]
  refine (Marks.law24_card hp (Sharing.weight_total I u d hd) hv).trans ?_
  have hi := Finset.card_filter_le Finset.univ (fun i => 0 < Sharing.weight I u d i)
  rw [Finset.card_univ,Fintype.card_fin D.support.card] at hi
  exact Nat.add_le_add (hi.trans hs) (Nat.mul_le_mul_right _ (fresh_bound I v))

#print axioms n_time
#print axioms b_time
#print axioms width_bound
#print axioms bits_bound
#print axioms cells_bound
end WTAP.Frontier.Purchase
