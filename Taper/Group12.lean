module

public import Taper.Book
public import Taper.Block12
public import Taper.Block13
public import Taper.Block14
public import Taper.Block15

@[expose] public section

namespace WTAP.Taper.Result
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem pass24 : Pass d ys w24 p24 61 := by
  refine ⟨val24, by decide, ?_⟩
  apply nine
  · exact ⟨v24_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v24_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v24_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v24_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v24_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v24_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v24_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v24_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v24_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 61) eq)⟩
theorem pass25 : Pass d ys w25 p25 36 := by
  refine ⟨val25, by decide, ?_⟩
  apply nine
  · exact ⟨v25_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v25_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v25_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v25_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v25_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v25_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v25_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v25_7,fun _ => lone25_7⟩
  · exact ⟨v25_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 36) eq)⟩
theorem ready12 : Ready d ys 12 z12 := ⟨w25,refl12,pass24,pass25⟩
def unit12 : Book 12 1 := leaf fit12 ready12

theorem pass26 : Pass d ys w26 p26 62 := by
  refine ⟨val26, by decide, ?_⟩
  apply nine
  · exact ⟨v26_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v26_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v26_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v26_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v26_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v26_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v26_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v26_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v26_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 62) eq)⟩
theorem pass27 : Pass d ys w27 p27 35 := by
  refine ⟨val27, by decide, ?_⟩
  apply nine
  · exact ⟨v27_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v27_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v27_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v27_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v27_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v27_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v27_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 35) eq)⟩
  · exact ⟨v27_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 35) eq)⟩
  · exact ⟨v27_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 35) eq)⟩
theorem ready13 : Ready d ys 13 z13 := ⟨w27,refl13,pass26,pass27⟩
def unit13 : Book 13 1 := leaf fit13 ready13

theorem pass28 : Pass d ys w28 p28 63 := by
  refine ⟨val28, by decide, ?_⟩
  apply nine
  · exact ⟨v28_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v28_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v28_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v28_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v28_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v28_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v28_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v28_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v28_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 63) eq)⟩
theorem pass29 : Pass d ys w29 p29 34 := by
  refine ⟨val29, by decide, ?_⟩
  apply nine
  · exact ⟨v29_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v29_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v29_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v29_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v29_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v29_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v29_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 34) eq)⟩
  · exact ⟨v29_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 34) eq)⟩
  · exact ⟨v29_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 34) eq)⟩
theorem ready14 : Ready d ys 14 z14 := ⟨w29,refl14,pass28,pass29⟩
def unit14 : Book 14 1 := leaf fit14 ready14

theorem pass30 : Pass d ys w30 p30 64 := by
  refine ⟨val30, by decide, ?_⟩
  apply nine
  · exact ⟨v30_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v30_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v30_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v30_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v30_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v30_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v30_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v30_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v30_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 64) eq)⟩
theorem pass31 : Pass d ys w31 p31 33 := by
  refine ⟨val31, by decide, ?_⟩
  apply nine
  · exact ⟨v31_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v31_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v31_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v31_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v31_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v31_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v31_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 33) eq)⟩
  · exact ⟨v31_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 33) eq)⟩
  · exact ⟨v31_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 33) eq)⟩
theorem ready15 : Ready d ys 15 z15 := ⟨w31,refl15,pass30,pass31⟩
def unit15 : Book 15 1 := leaf fit15 ready15

def group12 : Book 12 4 := (join (l := 12) (n := 2) (m := 2) (join (l := 12) (n := 1) (m := 1) unit12 unit13) (join (l := 14) (n := 1) (m := 1) unit14 unit15))

end WTAP.Taper.Result
