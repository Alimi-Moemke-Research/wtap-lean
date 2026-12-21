module

public import Uniform.Frontier.PurchaseView
public import Uniform.Frontier.PurchaseBound
public import Uniform.Frontier.HistorySharing

@[expose] public section

/-!
Close the single-vertex contract. Each conditional solver invocation
uses only the fresh labels and the marks at this cell. Its output bit
bound therefore contributes additively to the incoming grid width.
-/
namespace WTAP.Frontier.Purchase
open WTAP.Time Trimming Turing.MultiTapeTM

variable {s : Solver}

theorem shares (hs : Solves s) (I : Input) (a : Allocation.Prepared)
    (ha : Allocation.Cleared I (Selection.strongMode I) a) :
    Trace.Shares (run s) n b I a Strong.g (Trace.strongGain I) := by
  intro i D t hi u hused hsize
  let v : Raw.Vertices I := ⟨i,hi⟩
  let d := Trace.denominator a t
  let z : Sharing.Job := (context I.raw,v.val,d,t)
  have hp : 0 < d := Trace.denominator_pos ha t
  have hd : Codec.common t.2 ∣ d := dvd_mul_left _ _
  have hb : 24 ∣ d := Trace.denominator_bins ha t
  obtain ⟨q,hv,ht⟩ := Sharing.tickets_spec I v u d hp hd hb
  let x := Sharing.weight I u d
  have hx : ∑ j, x j = d := Sharing.weight_total I u d hd
  let A := Marks.law24 hp hx hv
  let tag := Marks.read x q
  have hr (j : Marks.Index x q) := local_result hs I v d t (tag j) (A.out j).2
    (Marks.read_spec hp hx hv j).2.2
  constructor
  · apply bound (s := s) (z := z) (a := a) hp (cells_bound I v d hp hd hb u hsize)
    intro c hc
    change c ∈ Sharing.tickets (context I.raw,v.val,d,t) at hc
    rw [ht] at hc
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    exact (hr (Marks.order x q j)).1
  · choose K hk hm using fun j => (hr j).2
    refine ⟨_,?_,Sharing.shared I v u d hp hd hv hused K hk⟩
    exact batch_view I v u d A tag (Marks.order x q) ht
      (fun j => (Marks.read_spec hp hx hv j).1)
      (fun j => (Marks.read_spec hp hx hv j).2.1) K hm

theorem complete (h : Cert.IntCheck.accepted = true)
    (ht : ComputableInPolyTime s Offer.dataEnc outputEnc) (hs : Solves s) :
    ∃ c e, History.Complete
      (History.controller (run s) n b c e Selection.select) (93333/50000) :=
  History.strong_of_sharing h (run_time ht) n_time b_time (shares hs)

#print axioms shares
#print axioms complete
end WTAP.Frontier.Purchase
