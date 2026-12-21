module

public import Uniform.Frontier.SeparatorProgram

@[expose] public section

/-!
Cost of generating the ordinary rows, compiling the parity graph and
reading the separating row from the resulting shore. All bounds hold
for arbitrary inputs, including ragged tables and negative weights.
-/
namespace WTAP.Frontier.Separator
open Turing.MultiTapeTM ComputableInPolyTime

abbrev pathsEnc := encList Flow.maskEnc
abbrev intsEnc := encList encIntBin
abbrev matrixEnc := encList intsEnc

variable {γ : Type} {src : γ ↪ List Bool} {m i : γ → ℕ} {a : γ → List ℤ}
    {P : γ → List (List Bool)} {U : γ → List (List ℤ)} {A : γ → List Bool}
    (hm : ComputableInPolyTime m src encUnary) (hi : ComputableInPolyTime i src encUnary)
    (hP : ComputableInPolyTime P src pathsEnc) (hU : ComputableInPolyTime U src matrixEnc)
    (hA : ComputableInPolyTime A src Flow.maskEnc) (ha : ComputableInPolyTime a src intsEnc)

include hm hi in
theorem axis_time (b : ℤ) :
    ComputableInPolyTime (fun z => axis (m z) (i z) b) src intsEnc :=
  listTabulate (g := fun z j => if decide (i z = j) then b else 0) hm
    (((hi.comp (fst _ _)).decide_eq' (snd _ _)).ite (const b) (const 0))

include hi hP in
theorem cover_time :
    ComputableInPolyTime (fun z => cover (P z) (i z)) src vectorEnc :=
  (const (-1)).prod (mapWithInput (f := fun z p => if p.getD (i z) false then (1 : ℤ) else 0) hP
    ((listGetDWithInput (snd _ _) (hi.comp (fst _ _)) false).ite (const 1) (const 0)))

theorem direct_time : ComputableInPolyTime direct inputEnc (encList vectorEnc) := by
  have P := (id' (encIn := inputEnc)).snd'.fst'
  have m := (length_list Flow.maskEnc).comp P
  have p := fst inputEnc encUnary
  have i := snd inputEnc encUnary
  have low := listTabulate (g := fun z => lower z.2.1.length) m
    ((const 0 (encOut := encIntBin)).prod (axis_time (m.comp p) i 1))
  have high := listTabulate (g := fun z => upper z.2.1.length) m
    ((const 1 (encOut := encIntBin)).prod (axis_time (m.comp p) i (-1)))
  have cov := listTabulate (g := fun z => cover z.2.1) ((id' (encIn := inputEnc)).fst')
    (cover_time i (P.comp p))
  exact (cons vectorEnc).comp (((const 1).prod (listTabulate (g := fun _ _ => (0 : ℤ)) m
    (const 0))).prod (listAppend' (listAppend' low high) cov))

theorem screen_time : ComputableInPolyTime screen queryEnc (encSilentOption vectorEnc) :=
  findWithInput (test := fun (z : Query) r => decide (Active.dot z.2 r < 0))
    (direct_time.comp (fst inputEnc vectorEnc))
    (intBin_lt' (Active.dot_time (fst queryEnc vectorEnc).snd' (snd queryEnc vectorEnc)) (const 0))

theorem oddBit_time : ComputableInPolyTime oddBit encIntBin encBool :=
  binary_testBit intBin_natAbs (const 0)

theorem complete_time : ComputableInPolyTime complete intsEnc Flow.maskEnc := by
  have A := ComputableInPolyTime.map oddBit_time
  exact (cons encBool).comp ((binary_testBit
    (unary_to_binary.comp (ParityCut.count_time.comp A)) (const 0)).prod A)

include hA ha in
theorem maskedSum_time :
    ComputableInPolyTime (fun z => maskedSum (A z) (a z)) src encIntBin := by
  have p := fst src encUnary
  have j := snd src encUnary
  exact intBin_sum.comp (listTabulate
    (g := fun z k => if (A z).getD k false then (a z).getD k 0 else 0)
    ((length_list encBool).comp hA)
    ((listGetDWithInput (hA.comp p) j false).ite (listGetDWithInput (ha.comp p) j 0) (const 0)))

include hi hU in
theorem column_time : ComputableInPolyTime (fun z => column (U z) (i z)) src intsEnc :=
  mapWithInput (f := fun z (r : List ℤ) => r.getD (i z) 0) hU
    (listGetDWithInput (snd _ _) (hi.comp (fst _ _)) 0)

include ha in
theorem edge_time {w : γ → ℤ} (hw : ComputableInPolyTime w src encIntBin) :
    ComputableInPolyTime (fun z => edge (a z) (w z)) src Flow.edgeEnc :=
  ((ParityCut.first_time.comp (complete_time.comp ha)).prod
    (ParityCut.second_time.comp (complete_time.comp ha))).prod (intBin_toNat.comp hw)

theorem linkEdge_time : ComputableInPolyTime (fun z : Query × ℕ => linkEdge z.1 z.2)
    (encProd queryEnc encUnary) Flow.edgeEnc := by
  have q := fst queryEnc encUnary
  have i := snd queryEnc encUnary
  have A := listGetDWithInput q.fst'.snd'.fst' i []
  exact edge_time (mapWithInput (f := fun (z : Query × ℕ) => maskedSum (z.1.1.2.1.getD z.2 []))
    q.fst'.snd'.snd' (maskedSum_time (A.comp (fst _ intsEnc)) (snd _ intsEnc)))
    (listGetDWithInput q.snd'.snd' i 0)

theorem slackEdge_time : ComputableInPolyTime (fun z : Query × ℕ => slackEdge z.1 z.2)
    (encProd queryEnc encUnary) Flow.edgeEnc := by
  have q := fst queryEnc encUnary
  have i := snd queryEnc encUnary
  exact edge_time ((ComputableInPolyTime.map intBin_neg).comp (column_time i q.fst'.snd'.snd'))
    (Active.dot_time q.snd' (cover_time i q.fst'.snd'.fst'))

theorem graph_time : ComputableInPolyTime graph queryEnc ParityCut.inputEnc := by
  have d := fst inputEnc vectorEnc
  have m := (length_list Flow.maskEnc).comp d.snd'.fst'
  exact ((unary_add' d.fst' (const 1)).prod (listAppend'
    (listTabulate (g := linkEdge) m linkEdge_time)
    (listTabulate (g := slackEdge) d.fst' slackEdge_time))).prod
    (complete_time.comp ((ComputableInPolyTime.map intBin_sum).comp d.snd'.snd'))

include hm hA in
theorem shore_time : ComputableInPolyTime (fun z => shore (m z) (A z)) src Flow.maskEnc := by
  have W := hA.comp (fst src encUnary)
  exact listTabulate (g := fun z j => !(decide ((A z).getD (j+1) false = (A z).getD 0 false)))
    hm (bool_not.comp ((listGetDWithInput W (unary_add' (snd _ _) (const 1)) false).decide_eq'
      (listGetDWithInput W (const 0) false)))

variable {d : γ → Input} (hd : ComputableInPolyTime d src inputEnc)

include hd hA in
theorem recover_time :
    ComputableInPolyTime (fun z => recover (d z) (A z)) src Flow.maskEnc := by
  have S := shore_time hd.fst' hA
  exact listTabulate (g := fun z k =>
      oddBit (maskedSum (shore (d z).1 (A z)) (column (d z).2.2 k))) hd.fst'
    (oddBit_time.comp (maskedSum_time (S.comp (fst _ _))
      (column_time (snd _ _) (hd.snd'.snd'.comp (fst _ _)))))

theorem rounded_time : ComputableInPolyTime rounded encUnary encIntBin :=
  intBin_add' (intBin_natCast.comp unary_to_binary)
    ((binary_testBit unary_to_binary (const 0)).ite (const 1) (const 0))

include hd hA in
theorem oddVector_time :
    ComputableInPolyTime (fun z => oddVector (d z) (A z)) src vectorEnc := by
  have c := intBin_natCast.comp (unary_to_binary.comp (ParityCut.count_time.comp hA))
  exact (intBin_neg.comp (intBin_add' c (const 1))).prod
    (mapWithInput (f := fun z p => rounded (ParityCut.count (ParityCut.inside (d z).1 p (A z))))
      hd.snd'.fst' (rounded_time.comp (ParityCut.count_time.comp
        (ParityCut.inside_time (hd.fst'.comp (fst _ _)) (snd _ _) (hA.comp (fst _ _))))))

theorem finish_time : ComputableInPolyTime finish queryEnc (encSilentOption vectorEnc) := by
  have d := fst inputEnc vectorEnc
  have a := ParityCut.answer_time.comp graph_time
  have h := intBin_lt' (intBin_natCast.comp a.fst') (snd inputEnc vectorEnc).fst'
  exact (d.fst'.decide_eq' (const 0)).ite (const none)
    (h.ite ((optionSome vectorEnc).comp (oddVector_time (recover_time a.snd' d) d)) (const none))

theorem run_time : ComputableInPolyTime run (encProd inputEnc vectorEnc) (encSilentOption vectorEnc) :=
  optionElimWithInput (body := fun _ => some) screen_time finish_time
    ((optionSome vectorEnc).comp (snd _ _))

#print axioms run_time
end WTAP.Frontier.Separator
