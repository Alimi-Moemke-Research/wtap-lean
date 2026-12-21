module

public import Taper.Book
public import Taper.Block20
public import Taper.Block21
public import Taper.Block22
public import Taper.Block23

@[expose] public section

namespace WTAP.Taper.Result
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem pass40 : Pass d ys w40 p40 69 := by
  refine ⟨val40, by decide, ?_⟩
  apply nine
  · exact ⟨v40_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v40_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v40_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v40_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v40_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v40_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v40_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v40_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v40_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 69) eq)⟩
theorem pass41 : Pass d ys w41 p41 28 := by
  refine ⟨val41, by decide, ?_⟩
  apply nine
  · exact ⟨v41_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v41_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v41_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v41_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v41_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v41_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v41_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 28) eq)⟩
  · exact ⟨v41_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 28) eq)⟩
  · exact ⟨v41_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 28) eq)⟩
theorem ready20 : Ready d ys 20 z20 := ⟨w41,refl20,pass40,pass41⟩
def unit20 : Book 20 1 := leaf fit20 ready20

theorem pass42 : Pass d ys w42 p42 70 := by
  refine ⟨val42, by decide, ?_⟩
  apply nine
  · exact ⟨v42_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v42_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v42_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v42_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v42_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v42_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v42_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v42_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v42_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 70) eq)⟩
theorem pass43 : Pass d ys w43 p43 27 := by
  refine ⟨val43, by decide, ?_⟩
  apply nine
  · exact ⟨v43_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v43_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v43_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v43_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v43_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v43_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v43_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 27) eq)⟩
  · exact ⟨v43_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 27) eq)⟩
  · exact ⟨v43_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 27) eq)⟩
theorem ready21 : Ready d ys 21 z21 := ⟨w43,refl21,pass42,pass43⟩
def unit21 : Book 21 1 := leaf fit21 ready21

theorem pass44 : Pass d ys w44 p44 71 := by
  refine ⟨val44, by decide, ?_⟩
  apply nine
  · exact ⟨v44_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v44_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v44_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v44_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v44_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v44_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v44_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v44_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v44_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 71) eq)⟩
theorem pass45 : Pass d ys w45 p45 26 := by
  refine ⟨val45, by decide, ?_⟩
  apply nine
  · exact ⟨v45_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v45_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v45_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v45_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v45_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v45_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v45_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 26) eq)⟩
  · exact ⟨v45_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 26) eq)⟩
  · exact ⟨v45_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 26) eq)⟩
theorem ready22 : Ready d ys 22 z22 := ⟨w45,refl22,pass44,pass45⟩
def unit22 : Book 22 1 := leaf fit22 ready22

theorem pass46 : Pass d ys w46 p46 72 := by
  refine ⟨val46, by decide, ?_⟩
  apply nine
  · exact ⟨v46_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v46_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v46_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v46_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v46_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v46_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v46_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v46_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v46_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 72) eq)⟩
theorem pass47 : Pass d ys w47 p47 25 := by
  refine ⟨val47, by decide, ?_⟩
  apply nine
  · exact ⟨v47_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v47_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v47_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v47_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v47_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v47_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v47_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 25) eq)⟩
  · exact ⟨v47_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 25) eq)⟩
  · exact ⟨v47_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 25) eq)⟩
theorem ready23 : Ready d ys 23 z23 := ⟨w47,refl23,pass46,pass47⟩
def unit23 : Book 23 1 := leaf fit23 ready23

def group20 : Book 20 4 := (join (l := 20) (n := 2) (m := 2) (join (l := 20) (n := 1) (m := 1) unit20 unit21) (join (l := 22) (n := 1) (m := 1) unit22 unit23))

end WTAP.Taper.Result
