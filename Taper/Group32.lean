module

public import Taper.Book
public import Taper.Block32
public import Taper.Block33
public import Taper.Block34
public import Taper.Block35

@[expose] public section

namespace WTAP.Taper.Result
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem pass64 : Pass d ys w64 p64 81 := by
  refine ⟨val64, by decide, ?_⟩
  apply nine
  · exact ⟨v64_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v64_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v64_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v64_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v64_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v64_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v64_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v64_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v64_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 81) eq)⟩
theorem pass65 : Pass d ys w65 p65 16 := by
  refine ⟨val65, by decide, ?_⟩
  apply nine
  · exact ⟨v65_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v65_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v65_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v65_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v65_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 16) eq)⟩
  · exact ⟨v65_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 16) eq)⟩
  · exact ⟨v65_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 16) eq)⟩
  · exact ⟨v65_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 16) eq)⟩
  · exact ⟨v65_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 16) eq)⟩
theorem ready32 : Ready d ys 32 z32 := ⟨w65,refl32,pass64,pass65⟩
def unit32 : Book 32 1 := leaf fit32 ready32

theorem pass66 : Pass d ys w66 p66 82 := by
  refine ⟨val66, by decide, ?_⟩
  apply nine
  · exact ⟨v66_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v66_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v66_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v66_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v66_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v66_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v66_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v66_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v66_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 82) eq)⟩
theorem pass67 : Pass d ys w67 p67 15 := by
  refine ⟨val67, by decide, ?_⟩
  apply nine
  · exact ⟨v67_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v67_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v67_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v67_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v67_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 15) eq)⟩
  · exact ⟨v67_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 15) eq)⟩
  · exact ⟨v67_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 15) eq)⟩
  · exact ⟨v67_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 15) eq)⟩
  · exact ⟨v67_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 15) eq)⟩
theorem ready33 : Ready d ys 33 z33 := ⟨w67,refl33,pass66,pass67⟩
def unit33 : Book 33 1 := leaf fit33 ready33

theorem pass68 : Pass d ys w68 p68 83 := by
  refine ⟨val68, by decide, ?_⟩
  apply nine
  · exact ⟨v68_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v68_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v68_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v68_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v68_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v68_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v68_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v68_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v68_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 83) eq)⟩
theorem pass69 : Pass d ys w69 p69 14 := by
  refine ⟨val69, by decide, ?_⟩
  apply nine
  · exact ⟨v69_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v69_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v69_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v69_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v69_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 14) eq)⟩
  · exact ⟨v69_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 14) eq)⟩
  · exact ⟨v69_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 14) eq)⟩
  · exact ⟨v69_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 14) eq)⟩
  · exact ⟨v69_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 14) eq)⟩
theorem ready34 : Ready d ys 34 z34 := ⟨w69,refl34,pass68,pass69⟩
def unit34 : Book 34 1 := leaf fit34 ready34

theorem pass70 : Pass d ys w70 p70 84 := by
  refine ⟨val70, by decide, ?_⟩
  apply nine
  · exact ⟨v70_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v70_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v70_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v70_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v70_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v70_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v70_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v70_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v70_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 84) eq)⟩
theorem pass71 : Pass d ys w71 p71 13 := by
  refine ⟨val71, by decide, ?_⟩
  apply nine
  · exact ⟨v71_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v71_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v71_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v71_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v71_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 13) eq)⟩
  · exact ⟨v71_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 13) eq)⟩
  · exact ⟨v71_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 13) eq)⟩
  · exact ⟨v71_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 13) eq)⟩
  · exact ⟨v71_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 13) eq)⟩
theorem ready35 : Ready d ys 35 z35 := ⟨w71,refl35,pass70,pass71⟩
def unit35 : Book 35 1 := leaf fit35 ready35

def group32 : Book 32 4 := (join (l := 32) (n := 2) (m := 2) (join (l := 32) (n := 1) (m := 1) unit32 unit33) (join (l := 34) (n := 1) (m := 1) unit34 unit35))

end WTAP.Taper.Result
