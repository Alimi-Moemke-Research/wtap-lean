module

public import Run.LocalCone

@[expose] public section

/-!
A uniform machine for the binary local problem. It constructs the exact
residual at the singleton columns. Everything after that initialization
uses the existing active-face walk, separator and output routine.
-/
namespace WTAP.Frontier.ExactLocal
open WTAP.Time Decomp Turing.MultiTapeTM ComputableInPolyTime
open Active (Oracle Faithful KernelBound edgeLoad edgeLoad_time edgeLoad_spec
  sumLab history history_time history_spec sum_pack sum_vec pack finish finish_spec
  finish_time offer_faithful kernelBound_exists)

def initial (a : Offer.Data) : Active.Point :=
  let d : ℤ := a.2.1
  (d,(a.2.2.2.2.map fun t => min d t) ++
    (List.range a.1.1).map fun e => d - min (edgeLoad a e) d)

private theorem min_time {α : Type} {src : α ↪ Tape} {x y : α → ℤ}
    (hx : ComputableInPolyTime x src encIntBin)
    (hy : ComputableInPolyTime y src encIntBin) :
    ComputableInPolyTime (fun z => min (x z) (y z)) src encIntBin := by
  simpa only [min_def,decide_eq_true_eq] using (intBin_le' hx hy).ite hx hy

theorem initial_time : ComputableInPolyTime initial Offer.dataEnc Separator.vectorEnc := by
  have a := id' (encIn := Offer.dataEnc)
  have d := intBin_natCast.comp a.snd'.fst'
  have orig := mapWithInput
    (f := fun (x : Offer.Data) (t : ℤ) => min (x.2.1 : ℤ) t)
    a.snd'.snd'.snd'.snd'
    (min_time (d.comp (fst _ _)) (snd _ _))
  have x := fst Offer.dataEnc encUnary
  have r := intBin_sub' (d.comp x) (min_time edgeLoad_time (d.comp x))
  have extra := listTabulate (g := fun (x : Offer.Data) e =>
    (x.2.1 : ℤ) - min (edgeLoad x e) x.2.1) a.fst'.fst' r
  exact d.prod ((listAppend encIntBin).comp (orig.prod extra))

theorem initial_spec {p n : ℕ} (P : Fin p → Finset (Fin n)) (U : Fin n → Fin n → ℤ)
    (d u b : ℕ) (z : Fin p → ℤ) :
    initial (Separator.encode (Local.augment P) U finSumFinEquiv.symm (Equiv.refl _),
      d,u,b,List.ofFn z) = Separator.vec finSumFinEquiv.symm (initialPoint P d z) := by
  refine Prod.ext rfl ?_
  rw [Separator.vec,Offer.split_labels (fun i => initialPoint P d z (some i))]
  simp only [initial,List.map_ofFn]
  exact congrArg (List.append _) (Codec.tabulate fun e =>
    congrArg (fun w : ℤ => (d : ℤ) - min w d) (edgeLoad_spec P U d u b z e))

def solve (C : KernelBound) (run : Oracle) (z : Offer.Data) : Purchase.Output :=
  let x := initial z
  let f := precision z.2.2.1 z.2.2.2.1
  finish z.2.2.2.2.length x (history C run z.1 f x)

theorem solve_time (C : KernelBound) {run : Oracle} (ht : Active.Fast run) :
    ComputableInPolyTime (solve C run) Offer.dataEnc Purchase.outputEnc := by
  have z := id' (encIn := Offer.dataEnc)
  have w := z.snd'.snd'
  have p := (length_list encIntBin).comp w.snd'.snd'
  have u := w.fst'
  have f := unary_add' (unary_add' w.snd'.fst' (unary_mul' u (unary_add' u (const 2)))) (const 1)
  exact finish_time.comp (p.prod (initial_time.prod (history_time C ht z.fst' f initial_time)))

theorem solve_spec (C : KernelBound) {p n : ℕ} (P : Fin p → Finset (Fin n))
    (U : Fin n → Fin n → ℤ) {d u b : ℕ} {y : Fin p → ℝ} {z : Fin p → ℤ}
    (hd : 0 < d) (hb : d ≤ 2^b) (hy : ∀ l, 0 ≤ y l)
    (hz : ∀ l, (z l : ℝ) = d * y l) (hi : Local.OddIntegral (Local.augment P))
    (ht : Local.Binary.TwoLaminar P)
    (hu : 1 + Fintype.card (Fin p) + Fintype.card (Fin n) ≤ u)
    {s : Decomp.Sep (Fin p ⊕ Fin n) (Fin n)} {run : Oracle}
    (H : Faithful (Local.augment P) (sumLab p n) run
      (Separator.encode (Local.augment P) U finSumFinEquiv.symm (Equiv.refl _)) s) :
    solve C run (Separator.encode (Local.augment P) U finSumFinEquiv.symm (Equiv.refl _),
      d,u,b,List.ofFn z) = Purchase.code (compute C (sumLab p n) P s d u b z) := by
  let x := initialPoint P d z
  let r := direct C (sumLab p n) (Local.augment P) s
    (precision u b) (dim (Fin p ⊕ Fin n)) x
  have he : Fintype.card (Fin n) ≤ Fintype.card (Fin p ⊕ Fin n) := by
    rw [Fintype.card_sum]; omega
  have hu' : dim (Fin p ⊕ Fin n) ≤ u := by unfold dim; rw [Fintype.card_sum]; omega
  have hb' : (x none).toNat ≤ 2^b := by simpa [x,initialPoint] using hb
  obtain ⟨es,eq,h⟩ := history_spec C H hi he hu' hb' (initialCone hd hy hz hi ht)
  have heq : r = (es.foldr Result.cons (result0 _),r.2) := Prod.ext eq rfl
  have labels : pack finSumFinEquiv.symm = pack (sumLab p n) := funext sum_pack
  simp only [solve,List.length_ofFn,initial_spec,sum_vec]
  erw [h]
  change finish p (Separator.vec (sumLab p n) x) (es.reverse.map (pack (sumLab p n))) =
    Purchase.code (emit r x)
  rw [heq,← sum_vec,← labels]
  exact finish_spec x es r.2

theorem solves (C : KernelBound) : Solves (solve C Separator.run) := by
  intro I v hdeg d z y hd hy hz
  obtain ⟨s,H⟩ := offer_faithful I v
  have ht : Local.Binary.TwoLaminar (Offer.path I v) :=
    Local.Binary.binary_rows v (Events.pieceArms I) (Sharing.piece I v)
      (fun a => (Sharing.freshOrder I v a).property) hdeg
  have hb : d ≤ 2^d.size := (Nat.size_le.mp (le_refl d.size)).le
  have hi := Offer.integral I v
  have hu := (Offer.dimension_eq I v).ge
  exact ⟨_,solve_spec C (Offer.path I v) (Local.Signed.differences (Raw.tree I) v)
    hd hb hy hz hi ht hu H,
    compute_spec C (sumLab (Sharing.freshList I v).length I.e) hd hb hy hz hi ht H.correct hu⟩

theorem solver_exists :
    ∃ s : Purchase.Solver, ComputableInPolyTime s Offer.dataEnc Purchase.outputEnc ∧
      Solves s := by
  obtain ⟨C⟩ := kernelBound_exists
  exact ⟨solve C Separator.run,solve_time C Separator.run_time,solves C⟩

#print axioms solver_exists
end WTAP.Frontier.ExactLocal
