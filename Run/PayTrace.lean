module

public import Run.Pay
public import Uniform.Frontier.HistorySharing

@[expose] public section

/-!
Run each computed visit on the grid shared by the allocation and the incoming
law. The bounds for repair and compression are independent of the potential
and of the method used to make the shared purchase. The sliced potential
is needed only to prove that the terminal law covers every edge.
-/
noncomputable section
namespace WTAP.Frontier.Pay
open WTAP.Time Trimming RowCalc Trace BinaryEnvelope

variable {I : Input} {Y : ℝ → ℝ → ℝ} {P : Fin I.e → ℕ → ℝ → ℝ}
    {s : Fin I.e → ℕ → Side g}

theorem aligned (I : Input) : Price.Aligned (Allocation.arms I) Trim.size (realCounts I) :=
  ⟨Geometry.d_eq (Raw.realArms I) (Raw.realCut I) (Raw.key_injective I),
   Geometry.a_le (Raw.realArms I) (Raw.realCut I) (Raw.key_injective I)⟩

theorem exists_paid (H : Sliced.Certificate g μ k Y)
    (R : Sliced.Rows (Events.pieceArms I) (realCounts I) μ k Y s P) :
    ∃ w, Paid I P w :=
  Price.schedule_counts (Allocation.arms I) Trim.size (fun p => (Trim.size_pos p).le)
    (Geometry.retained (Raw.realArms I) (Raw.realCut I) (Raw.realOrdered I))
    (realCounts I) (aligned I) μ k H.hμ H.hk P R.hf R.hbranch R.hbud

abbrev gains (I : Input) (Y : ℝ → ℝ → ℝ) (P : Fin I.e → ℕ → ℝ → ℝ) : Gain I :=
  fun e => Sliced.gain Y μ (realCounts I e) (P e)

theorem activation_nonneg (I : Input) (e : Fin I.e) (i : ℕ) (hi : i < I.N) :
    0 ≤ (realCounts I e).d i := by
  rw [(aligned I).activation e ⟨i,hi⟩]
  exact Finset.sum_nonneg fun l _ =>
    mul_nonneg (Trim.size_pos l).le (add_nonneg
      ((Allocation.arms I).M_nonneg _ _ _ _) ((Allocation.arms I).M_nonneg _ _ _ _))

variable {z : Allocation.Prepared} {w : Weights I}
    {f : Sharing.Job → Compress.Table} {n b : History.Bill}

theorem allocation_grid (hz : Cleared I P z) {d : ℕ} (hd : z.1 ∣ d) :
    OnGrid d z.2 := by
  obtain ⟨q,he,_,h⟩ := hz.allocation
  apply grid_of_dvd
  rw [he]
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  exact (h j).trans hd

private theorem repair_spec {xs : List ℚ} {i : ℕ} {D : State I} {t : Compress.Table}
    (hw : Paid I P (Trace.cast I w))
    (he : Events.visit (context I.raw) xs i = (Events.order I i).map (Events.event I w))
    (hi : i < I.N) (v : Codec.View (realOrder I) D t) (hd : Uses D (allow I (i+1))) :
    let u := repair (context I.raw) xs i t
    u.1.length ≤ t.1.length + xs.length ∧
      ∃ Q : State I, Nonempty (Codec.View (realOrder I) Q u) ∧ Repaired I w i D Q := by
  let : DecidableEq (RealPiece I) := fun p q => Classical.propDecidable (p = q)
  have hn : ∀ l c, 0 ≤ w l c := fun l c => Rat.cast_nonneg.mp (hw.nonneg l c)
  have hl := Events.visit_length (context I.raw) xs i
  rw [he,List.length_map] at hl
  obtain ⟨len,step⟩ := Repair.visit_spec (realOrder I) (outLab I.e) (Events.plan I)
    w v i hi hd hn (Events.order I i) (Events.order_spec I i).1 (by
      ext a
      exact List.mem_toFinset.trans ((Events.order_spec I i).2 a))
  rw [repair,Events.paths_spec,he]
  exact ⟨len.trans (Nat.add_le_add_left hl _),step⟩

theorem advance_spec {c e : ℕ} (factor : FactorBound c e) (hz : Cleared I P z)
    (hw : Paid I P (Trace.cast I w))
    (he : ∀ i, Events.visit (context I.raw) z.2 i = (Events.order I i).map (Events.event I w))
    (hf : Shares f n b I z g (gains I Y P)) :
    History.Advances (advance f) (bill c e n b) I z g (gains I Y P) w := by
  intro i D t hi v hd size
  let x := context I.raw
  let s := f (job x z i t)
  let r := repair x z.2 i s
  obtain ⟨⟨hs,k,hk,hb,grid⟩,V,⟨vv⟩,shared⟩ := hf hi v hd size
  obtain ⟨hlen,R,⟨vr⟩,repaired⟩ := repair_spec hw (he i) hi vv shared.1
  obtain ⟨Q,hq,preserved,hcard⟩ := compress_spec I vr
  refine ⟨?_,Q,hq,Step.of_visit shared repaired preserved,hcard⟩
  have hdpos : 0 < denominator z t := Nat.mul_pos hz.positive (Codec.common_pos _)
  have hwidth : digits (denominator z t) ≤ digits (Codec.common t.2) + digits z.1 := by
    rw [Nat.add_comm]
    exact digits_mul hz.positive (Codec.common_pos _)
  have hdiv : z.1 ∣ denominator z t * k := (allocation_dvd t).trans (dvd_mul_right _ _)
  have hgrid : OnGrid (denominator z t * k) r.2 :=
    repair_grid x i grid (allocation_grid hz hdiv)
  have hsupport : r.1.length ≤ n x z + z.2.length :=
    hlen.trans (Nat.add_le_add_right hs _)
  have hc := compress_width factor vr (Nat.mul_pos hdpos hk) hgrid hsupport
  have hd := (digits_mul_pow hdpos hk hb).trans (Nat.add_le_add_right hwidth _)
  have hr : edges (context I.raw).1 = I.e := edges_eq I
  rw [bill,Events.count_spec,hr]
  exact hc.trans (by simp only [← Nat.add_assoc]; exact Nat.add_le_add_right hd _)

theorem packed {c e : ℕ} (H : Sliced.Certificate g μ k Y)
    (factor : FactorBound c e) (hz : Cleared I P z)
    (hf : Shares f n b I z g (gains I Y P)) :
    SolvedIn I (g + 2 * μ) (realOrder I) (Trace.parent I)
      (History.pack (advance f) (bill c e n b) (context I.raw,z)) := by
  obtain ⟨q,hq,hw,_⟩ := hz.allocation
  let w : Weights I := fun p j => q (.inl (p,j))
  have he : ∀ i, Events.visit (context I.raw) z.2 i = (Events.order I i).map (Events.event I w) := by
    intro i
    rw [hq]
    exact Events.visit_spec I q i
  obtain ⟨U,d,h₀,hs,hp,_⟩ := History.pack_spec (advance_spec factor hz hw he hf)
  apply solved_of_terminal I hp
  · apply Law.everywhere
    intro j
    exact Sliced.finish H (realCounts I j) (activation_nonneg I j) (P j)
      (fun i => (U i).miss (Trace.path I) j) (payment I w j)
      ((U 0).miss_le_one (Trace.path I) j)
      (Price.Paid.progress hw j _ (gains I Y P j)
        (fun i hi => (hs i hi).2.2.1 j) (fun i hi => (hs i hi).2.2.2 j))
  · have sp : Spend I.N U Trim.size g μ := by
      refine ⟨joint I g,repairCost I w,h₀,fun i hi => (hs i hi).2.1,?_,?_⟩
      · intro l
        have hlt : ((Events.pieceArms I).birth l).val < I.N := ((Events.pieceArms I).birth l).isLt
        simp only [joint,Exec.sharedCost,Finset.sum_ite_eq,Finset.mem_range,hlt,ite_true,le_refl]
      · intro l
        exact (((Events.plan I).cost_sum (Trace.cast I w) l).trans (hw.total l)).le
    exact sp.marginal

#print axioms exists_paid
#print axioms packed
end WTAP.Frontier.Pay
end
