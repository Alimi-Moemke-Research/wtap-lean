module

public import Taper.Book
public import Taper.Block8
public import Taper.Block9
public import Taper.Block10
public import Taper.Block11

@[expose] public section

namespace WTAP.Taper.Result
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem pass16 : Pass d ys w16 p16 57 := by
  refine ⟨val16, by decide, ?_⟩
  apply nine
  · exact ⟨v16_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v16_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v16_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v16_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v16_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v16_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v16_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v16_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v16_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 57) eq)⟩
theorem pass17 : Pass d ys w17 p17 40 := by
  refine ⟨val17, by decide, ?_⟩
  apply nine
  · exact ⟨v17_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v17_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v17_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v17_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v17_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v17_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v17_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v17_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 40) eq)⟩
  · exact ⟨v17_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 40) eq)⟩
theorem ready8 : Ready d ys 8 z8 := ⟨w17,refl8,pass16,pass17⟩
def unit8 : Book 8 1 := leaf fit8 ready8

theorem pass18 : Pass d ys w18 p18 58 := by
  refine ⟨val18, by decide, ?_⟩
  apply nine
  · exact ⟨v18_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v18_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v18_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v18_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v18_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v18_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v18_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v18_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v18_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 58) eq)⟩
theorem pass19 : Pass d ys w19 p19 39 := by
  refine ⟨val19, by decide, ?_⟩
  apply nine
  · exact ⟨v19_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v19_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v19_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v19_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v19_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v19_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v19_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v19_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 39) eq)⟩
  · exact ⟨v19_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 39) eq)⟩
theorem ready9 : Ready d ys 9 z9 := ⟨w19,refl9,pass18,pass19⟩
def unit9 : Book 9 1 := leaf fit9 ready9

theorem pass20 : Pass d ys w20 p20 59 := by
  refine ⟨val20, by decide, ?_⟩
  apply nine
  · exact ⟨v20_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v20_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v20_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v20_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v20_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v20_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v20_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v20_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v20_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 59) eq)⟩
theorem pass21 : Pass d ys w21 p21 38 := by
  refine ⟨val21, by decide, ?_⟩
  apply nine
  · exact ⟨v21_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v21_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v21_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v21_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v21_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v21_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v21_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v21_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 38) eq)⟩
  · exact ⟨v21_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 38) eq)⟩
theorem ready10 : Ready d ys 10 z10 := ⟨w21,refl10,pass20,pass21⟩
def unit10 : Book 10 1 := leaf fit10 ready10

theorem pass22 : Pass d ys w22 p22 60 := by
  refine ⟨val22, by decide, ?_⟩
  apply nine
  · exact ⟨v22_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v22_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v22_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v22_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v22_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v22_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v22_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v22_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v22_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 60) eq)⟩
theorem pass23 : Pass d ys w23 p23 37 := by
  refine ⟨val23, by decide, ?_⟩
  apply nine
  · exact ⟨v23_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v23_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v23_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v23_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v23_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v23_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v23_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v23_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 37) eq)⟩
  · exact ⟨v23_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 37) eq)⟩
theorem ready11 : Ready d ys 11 z11 := ⟨w23,refl11,pass22,pass23⟩
def unit11 : Book 11 1 := leaf fit11 ready11

def group8 : Book 8 4 := (join (l := 8) (n := 2) (m := 2) (join (l := 8) (n := 1) (m := 1) unit8 unit9) (join (l := 10) (n := 1) (m := 1) unit10 unit11))

end WTAP.Taper.Result
