module

public import Taper.Book
public import Taper.Block4
public import Taper.Block5
public import Taper.Block6
public import Taper.Block7

@[expose] public section

namespace WTAP.Taper.Result
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem pass8 : Pass d ys w8 p8 53 := by
  refine ⟨val8, by decide, ?_⟩
  apply nine
  · exact ⟨v8_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v8_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v8_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v8_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v8_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v8_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v8_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v8_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v8_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 53) eq)⟩
theorem pass9 : Pass d ys w9 p9 44 := by
  refine ⟨val9, by decide, ?_⟩
  apply nine
  · exact ⟨v9_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v9_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v9_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v9_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v9_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v9_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v9_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v9_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 44) eq)⟩
  · exact ⟨v9_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 44) eq)⟩
theorem ready4 : Ready d ys 4 z4 := ⟨w9,refl4,pass8,pass9⟩
def unit4 : Book 4 1 := leaf fit4 ready4

theorem pass10 : Pass d ys w10 p10 54 := by
  refine ⟨val10, by decide, ?_⟩
  apply nine
  · exact ⟨v10_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v10_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v10_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v10_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v10_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v10_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v10_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v10_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v10_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 54) eq)⟩
theorem pass11 : Pass d ys w11 p11 43 := by
  refine ⟨val11, by decide, ?_⟩
  apply nine
  · exact ⟨v11_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v11_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v11_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v11_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v11_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v11_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v11_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v11_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 43) eq)⟩
  · exact ⟨v11_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 43) eq)⟩
theorem ready5 : Ready d ys 5 z5 := ⟨w11,refl5,pass10,pass11⟩
def unit5 : Book 5 1 := leaf fit5 ready5

theorem pass12 : Pass d ys w12 p12 55 := by
  refine ⟨val12, by decide, ?_⟩
  apply nine
  · exact ⟨v12_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v12_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v12_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v12_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v12_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v12_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v12_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v12_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v12_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 55) eq)⟩
theorem pass13 : Pass d ys w13 p13 42 := by
  refine ⟨val13, by decide, ?_⟩
  apply nine
  · exact ⟨v13_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v13_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v13_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v13_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v13_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v13_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v13_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v13_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 42) eq)⟩
  · exact ⟨v13_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 42) eq)⟩
theorem ready6 : Ready d ys 6 z6 := ⟨w13,refl6,pass12,pass13⟩
def unit6 : Book 6 1 := leaf fit6 ready6

theorem pass14 : Pass d ys w14 p14 56 := by
  refine ⟨val14, by decide, ?_⟩
  apply nine
  · exact ⟨v14_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v14_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v14_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v14_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v14_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v14_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v14_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v14_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v14_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 56) eq)⟩
theorem pass15 : Pass d ys w15 p15 41 := by
  refine ⟨val15, by decide, ?_⟩
  apply nine
  · exact ⟨v15_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v15_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v15_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v15_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v15_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v15_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v15_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v15_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 41) eq)⟩
  · exact ⟨v15_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 41) eq)⟩
theorem ready7 : Ready d ys 7 z7 := ⟨w15,refl7,pass14,pass15⟩
def unit7 : Book 7 1 := leaf fit7 ready7

def group4 : Book 4 4 := (join (l := 4) (n := 2) (m := 2) (join (l := 4) (n := 1) (m := 1) unit4 unit5) (join (l := 6) (n := 1) (m := 1) unit6 unit7))

end WTAP.Taper.Result
