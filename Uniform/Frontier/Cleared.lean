module

public import Uniform.Frontier.Allocation
public import Uniform.Frontier.ScheduleGrid

@[expose] public section

/-!
Clear the exact LP answer together with the original input grid.
The factor 24 is for the equal probability bins in a strong visit.
The new denominator is output in binary, with its construction fully
charged to the preparatory computation.
-/
namespace WTAP.Frontier.Allocation
open WTAP.Time Trimming Turing.MultiTapeTM ComputableInPolyTime

abbrev Prepared := ℕ × List ℚ
abbrev preparedEnc := encProd encNat (encList encRat)

def clear (x : Context) (xs : List ℚ) : Prepared :=
  (24 * (x.2.1 * Codec.common xs),xs)

def prepare (select : Context → ScheduleData.Pricing) (x : Context) :=
  clear x (run select x)

theorem clear_time : ComputableInPolyTime (fun z : Context × List ℚ => clear z.1 z.2)
    (encProd contextEnc (encList encRat)) preparedEnc := by
  have x := fst contextEnc (encList encRat)
  have w := snd contextEnc (encList encRat)
  exact (binary_mul' (const 24) (binary_mul' x.snd'.fst' (Codec.common_time.comp w))).prod w

theorem prepare_time {select : Context → ScheduleData.Pricing}
    (ht : ComputableInPolyTime select contextEnc ScheduleData.pricingEnc) :
    ComputableInPolyTime (prepare select) contextEnc preparedEnc :=
  clear_time.comp (id'.prod (run_time ht))

variable (I : Input)

structure Cleared (m : Schedule.Mode (Fin I.e)) (z : Prepared) : Prop where
  positive : 0 < z.1
  bins : 24 ∣ z.1
  original : ∀ l, Algorithm.Grid z.1 (I.r l : ℝ)
  pieces : ∀ p : RealPiece I, Algorithm.Grid z.1 (Trim.size p)
  allocation : ∃ q : RealQuery.Column I → ℚ,
    z.2 = (RealQuery.columns I).map q ∧ Paid I m (fun p c => q (.inl (p,c))) ∧
    ∀ j, (q j).den ∣ z.1

theorem clear_spec {m : Schedule.Mode (Fin I.e)} {xs : List ℚ} (h : Result I m xs) :
    Cleared I m (clear (context I.raw) xs) := by
  obtain ⟨q,hq,hp⟩ := h
  have he : (context I.raw).2.1 = (Raw.trimData I).d := Selection.grid I
  let d := (Raw.trimData I).d
  have hd : d ∣ (clear (context I.raw) xs).1 := by
    rw [clear,he]
    exact (dvd_mul_right _ _).trans (dvd_mul_left _ _)
  have hc : Codec.common xs ∣ (clear (context I.raw) xs).1 :=
    (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  refine ⟨?_,dvd_mul_right _ _,?_,?_,q,hq,hp,?_⟩
  · rw [clear,he]
    exact Nat.mul_pos (by decide) (Nat.mul_pos (Raw.trimData I).positive (Codec.common_pos xs))
  · intro l
    apply Algorithm.Grid.enlarge _ hd
    exact ⟨Root.weight I l,by rw [Int.cast_natCast]; exact Root.weight_val I l⟩
  · intro p
    apply Algorithm.Grid.enlarge _ hd
    exact ⟨(realTable I).weight p,by rw [Int.cast_natCast]; exact (realTable_correct I).weight p⟩
  · intro j
    apply (Codec.common_dvd xs _).mp hc
    rw [hq]
    exact List.mem_map_of_mem ((RealQuery.columns_enum I).2 j)

theorem prepare_spec {select : Context → ScheduleData.Pricing}
    (m : Schedule.Mode (Fin I.e)) (h : select (context I.raw) = ScheduleData.pricing I m)
    (hm : m.allowed (Raw.tree I) (realCounts I)) :
    Cleared I m (prepare select (context I.raw)) :=
  clear_spec I (run_spec I m h hm)

theorem strong_prepared :
    Cleared I (Selection.strongMode I) (prepare Selection.select (context I.raw)) :=
  prepare_spec I (Selection.strongMode I) (Selection.select_spec I) (Selection.strong_allowed I)

#print axioms prepare_time
#print axioms strong_prepared
end WTAP.Frontier.Allocation
