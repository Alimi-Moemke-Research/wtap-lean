module

public import Run.BatchTime
public import Run.BatchGrid

@[expose] public section

/-!
The joint LP output is in unconditional units. Each positive parent
receives a local distribution at its own conditional offers. The table
after collecting equal masks represents precisely the mixture of these
laws, including when several outcomes have the same union.
-/
noncomputable section
namespace WTAP.Frontier.ExactBatch
open WTAP.Time Trimming Purchase Finset

variable {s : Purchase.Solver} {I : Input} {D : Law (RealPiece I)} {t : Compress.Table}

private def input (v : Raw.Vertices I) (t : Compress.Table) (d : ℕ)
    {m : ℕ} (q : Fin m → Sharing.Count I v → ℚ) : Args :=
  ((context I.raw,v.val,d,t),List.ofFn fun i => List.ofFn (q i))

private theorem query_spec (v : Raw.Vertices I) (t : Compress.Table) (d : ℕ)
    {m : ℕ} (q : Fin m → Sharing.Count I v → ℚ) (i : Fin m) :
    let z := input v t d q
    let r := (tag z i.val).2.1 * grid z
    query z i.val = (Offer.matrix I v,r,Offer.dimension I v,r.size,
      List.ofFn fun l => (Codec.numerator (d * grid z) (q i l) : ℤ)) := by
  have he : edges (context I.raw).1 = I.e := edges_eq I
  simp only [query,input,Offer.sep_spec,Sharing.fresh_spec,List.length_ofFn,
    he,Raw.tab_get,List.map_ofFn]
  rfl

private theorem parent_spec (hs : ExactLocal.Solves s)
    (v : Raw.Vertices I) (u : Codec.View (realOrder I) D t)
    (d : ℕ) (q : Fin D.support.card → Sharing.Count I v → ℚ)
    (hdeg : (univ.filter fun e => (Raw.tree I).src e = v).card ≤ 2)
    (hd : 0 < d) (hc : Codec.common t.2 ∣ d) (hn : ∀ i l, 0 ≤ (q i l : ℝ))
    (i : Fin D.support.card) :
    let z := input v t d q
    let p := D.p (u.order i).val
    Small s z (width (context I.raw)) i.val ∧
    ∃ K : Local.Law (Finset (Sharing.Count I v)),
      (∀ l, K.prob (fun S => l ∈ S) ≤ (q i l:ℝ) / p) ∧
      (∀ e, min (Local.load (Offer.path I v) (fun l => (q i l:ℝ) / p) e) 1 ≤
        K.prob (fun S => Local.Hits (Offer.path I v) S e)) ∧
      ∀ φ : Tape → ℝ, evalRows (item s z i.val) φ = p * K.avg
        (fun S => φ (mask (realOrder I) (Orders.combine (Sharing.piece I v)
          ((u.order i).val,S)))) := by
  intro z p
  let a := (tag z i.val).2.1
  let r := a * grid z
  let x := fun l => (Codec.numerator (d * grid z) (q i l) : ℤ)
  let y := fun l => (q i l:ℝ) / p
  have hp : 0 < p := Codec.mem_support.mp (u.order i).property
  have ha : (a:ℝ) = d * p := (Sharing.weight_eq I u d hc i).symm
  have hpos : 0 < a := Nat.cast_pos (α := ℝ) |>.mp (ha.symm ▸ mul_pos (Nat.cast_pos.mpr hd) hp)
  have hr : 0 < r := Nat.mul_pos hpos (Codec.common_pos _)
  have hy : ∀ l, 0 ≤ y l := fun l => div_nonneg (hn i l) hp.le
  have hx (l) : (x l:ℝ) = (r:ℝ)*y l := by
    have hg : (Codec.numerator (d * grid z) (q i l) : ℝ) = d * (grid z:ℝ) * (q i l:ℝ) :=
      grid_num (context I.raw,v.val,d,t) q hn i l
    rw [show (x l:ℝ) = _ from Int.cast_natCast _,hg]
    dsimp only [r,y]
    rw [Nat.cast_mul,ha]
    field_simp
  have htag : Placement.mass d a = p := by
    rw [Placement.mass,ha,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hd).ne']
  obtain ⟨Q,hQ,hsize,⟨k,hk,hk',he⟩,K,hK,hm,hh⟩ := hs I v hdeg r x y hr hy hx
  have eq : s (query z i.val) = code Q :=
    (congrArg s (query_spec v t d q i)).trans hQ
  have hw : Offer.dimension I v ≤ width (context I.raw) := width_bound I v
  refine ⟨?_,K.list,hm,hh,?_⟩
  · rw [Small,eq,Purchase.code,List.length_map]
    exact ⟨hsize.trans hw,hpos,k,hk,hk'.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul hw hw)),he⟩
  · intro φ
    rw [item,eq,eval_code _ _ hK]
    rw [show Placement.mass z.1.2.2.1 (tag z i.val).2.1 = p from htag]
    exact congrArg (fun f => p * K.list.avg f) (funext fun S =>
      congrArg φ (expanded_eq I v u d (c := tag z i.val) (i := i) rfl S))

private theorem eval_items (s : Solver) (z : Args) (is : List ℕ) (φ : Tape → ℝ) :
    evalRows (is.flatMap (item s z)) φ =
      (is.map fun i => evalRows (item s z i) φ).sum := by
  induction is with
  | nil => simp [evalRows]
  | cons i is ih =>
    simp only [evalRows,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]

theorem run_spec (hs : ExactLocal.Solves s)
    (v : Raw.Vertices I) (u : Codec.View (realOrder I) D t)
    (a : Allocation.Prepared) (d : ℕ) (q : Fin D.support.card → Sharing.Count I v → ℚ)
    (hdeg : (univ.filter fun e => (Raw.tree I).src e = v).card ≤ 2)
    (hsize : D.support.card ≤ 1 + Fintype.card (RealPiece I) + I.e)
    (hd : 0 < d) (hc : Codec.common t.2 ∣ d) (hn : ∀ i l, 0 ≤ (q i l : ℝ))
    (hg : ∃ k : ℕ, 0 < k ∧ k ≤ 2^JointLP.bits D.support.card (Sharing.freshList I v).length I.e ∧
      ∀ i l, (q i l).den ∣ d*k) :
    Output v u a d q (run s ((context I.raw,v.val,d,t),List.ofFn fun i => List.ofFn (q i))) := by
  let z := input v t d q
  have hz : z.2.length = D.support.card := List.length_ofFn
  have h := parent_spec hs v u d q hdeg hd hc hn
  choose K hm hh he using fun i => (h i).2
  refine ⟨?_,K,hm,hh,?_⟩
  · have hs' : D.support.card ≤ width (context I.raw) := hsize.trans_eq (Purchase.width_eq I).symm
    apply shared_bound a (z := z) hd (hz.le.trans hs')
    · obtain ⟨k,hk,hb,hr⟩ := hg
      refine (grid_bound (context I.raw,v.val,d,t) q hn hk hr).trans
        (hb.trans (Nat.pow_le_pow_right (by decide) ?_))
      have hp : (Sharing.freshList I v).length ≤ width (context I.raw) := by
        have h := width_bound I v
        omega
      have hi : I.e ≤ width (context I.raw) := by rw [Purchase.width_eq]; omega
      change JointLP.bits _ _ _ ≤ JointLP.bits (width (context I.raw))
        (width (context I.raw)) (width (context I.raw))
      unfold JointLP.bits
      gcongr
    · intro i hi
      exact (h ⟨i,hi.trans_eq hz⟩).1
  · change Nonempty (Codec.View _ _ (run s z))
    apply collect_view
    intro φ
    rw [eval_items,hz,Codec.tabulate (n := D.support.card) (g := fun i =>
      evalRows (item s z i.val) φ) (fun _ => rfl),List.sum_ofFn]
    erw [JointBuy.buy,Orders.update_expect,JointBuy.pairs_avg]
    exact sum_congr rfl fun i _ => he i φ

#print axioms run_spec
end WTAP.Frontier.ExactBatch
end
