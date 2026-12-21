module

public import Taper.Book
public import Taper.Block16
public import Taper.Block17
public import Taper.Block18
public import Taper.Block19

@[expose] public section

namespace WTAP.Taper.Result
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem pass32 : Pass d ys w32 p32 65 := by
  refine ⟨val32, by decide, ?_⟩
  apply nine
  · exact ⟨v32_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v32_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v32_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v32_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v32_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v32_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v32_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v32_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v32_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 65) eq)⟩
theorem pass33 : Pass d ys w33 p33 32 := by
  refine ⟨val33, by decide, ?_⟩
  apply nine
  · exact ⟨v33_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v33_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v33_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v33_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v33_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v33_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v33_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 32) eq)⟩
  · exact ⟨v33_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 32) eq)⟩
  · exact ⟨v33_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 32) eq)⟩
theorem ready16 : Ready d ys 16 z16 := ⟨w33,refl16,pass32,pass33⟩
def unit16 : Book 16 1 := leaf fit16 ready16

theorem pass34 : Pass d ys w34 p34 66 := by
  refine ⟨val34, by decide, ?_⟩
  apply nine
  · exact ⟨v34_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v34_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v34_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v34_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v34_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v34_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v34_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v34_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v34_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 66) eq)⟩
theorem pass35 : Pass d ys w35 p35 31 := by
  refine ⟨val35, by decide, ?_⟩
  apply nine
  · exact ⟨v35_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v35_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v35_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v35_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v35_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v35_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v35_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 31) eq)⟩
  · exact ⟨v35_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 31) eq)⟩
  · exact ⟨v35_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 31) eq)⟩
theorem ready17 : Ready d ys 17 z17 := ⟨w35,refl17,pass34,pass35⟩
def unit17 : Book 17 1 := leaf fit17 ready17

theorem pass36 : Pass d ys w36 p36 67 := by
  refine ⟨val36, by decide, ?_⟩
  apply nine
  · exact ⟨v36_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v36_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v36_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v36_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v36_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v36_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v36_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v36_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v36_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 67) eq)⟩
theorem pass37 : Pass d ys w37 p37 30 := by
  refine ⟨val37, by decide, ?_⟩
  apply nine
  · exact ⟨v37_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v37_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v37_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v37_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v37_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v37_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v37_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 30) eq)⟩
  · exact ⟨v37_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 30) eq)⟩
  · exact ⟨v37_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 30) eq)⟩
theorem ready18 : Ready d ys 18 z18 := ⟨w37,refl18,pass36,pass37⟩
def unit18 : Book 18 1 := leaf fit18 ready18

theorem pass38 : Pass d ys w38 p38 68 := by
  refine ⟨val38, by decide, ?_⟩
  apply nine
  · exact ⟨v38_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v38_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v38_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v38_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v38_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v38_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v38_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v38_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v38_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 68) eq)⟩
theorem pass39 : Pass d ys w39 p39 29 := by
  refine ⟨val39, by decide, ?_⟩
  apply nine
  · exact ⟨v39_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v39_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v39_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v39_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v39_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v39_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v39_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 29) eq)⟩
  · exact ⟨v39_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 29) eq)⟩
  · exact ⟨v39_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 29) eq)⟩
theorem ready19 : Ready d ys 19 z19 := ⟨w39,refl19,pass38,pass39⟩
def unit19 : Book 19 1 := leaf fit19 ready19

def group16 : Book 16 4 := (join (l := 16) (n := 2) (m := 2) (join (l := 16) (n := 1) (m := 1) unit16 unit17) (join (l := 18) (n := 1) (m := 1) unit18 unit19))

end WTAP.Taper.Result
