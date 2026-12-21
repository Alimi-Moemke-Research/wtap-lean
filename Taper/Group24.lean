module

public import Taper.Book
public import Taper.Block24
public import Taper.Block25
public import Taper.Block26
public import Taper.Block27

@[expose] public section

namespace WTAP.Taper.Result
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem pass48 : Pass d ys w48 p48 73 := by
  refine ⟨val48, by decide, ?_⟩
  apply nine
  · exact ⟨v48_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v48_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v48_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v48_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v48_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v48_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v48_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v48_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v48_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 73) eq)⟩
theorem pass49 : Pass d ys w49 p49 24 := by
  refine ⟨val49, by decide, ?_⟩
  apply nine
  · exact ⟨v49_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v49_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v49_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v49_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v49_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v49_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v49_6,fun _ => lone49_6⟩
  · exact ⟨v49_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 24) eq)⟩
  · exact ⟨v49_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 24) eq)⟩
theorem ready24 : Ready d ys 24 z24 := ⟨w49,refl24,pass48,pass49⟩
def unit24 : Book 24 1 := leaf fit24 ready24

theorem pass50 : Pass d ys w50 p50 74 := by
  refine ⟨val50, by decide, ?_⟩
  apply nine
  · exact ⟨v50_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v50_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v50_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v50_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v50_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v50_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v50_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v50_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v50_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 74) eq)⟩
theorem pass51 : Pass d ys w51 p51 23 := by
  refine ⟨val51, by decide, ?_⟩
  apply nine
  · exact ⟨v51_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v51_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v51_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v51_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v51_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v51_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 23) eq)⟩
  · exact ⟨v51_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 23) eq)⟩
  · exact ⟨v51_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 23) eq)⟩
  · exact ⟨v51_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 23) eq)⟩
theorem ready25 : Ready d ys 25 z25 := ⟨w51,refl25,pass50,pass51⟩
def unit25 : Book 25 1 := leaf fit25 ready25

theorem pass52 : Pass d ys w52 p52 75 := by
  refine ⟨val52, by decide, ?_⟩
  apply nine
  · exact ⟨v52_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v52_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v52_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v52_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v52_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v52_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v52_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v52_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v52_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 75) eq)⟩
theorem pass53 : Pass d ys w53 p53 22 := by
  refine ⟨val53, by decide, ?_⟩
  apply nine
  · exact ⟨v53_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v53_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v53_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v53_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v53_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v53_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 22) eq)⟩
  · exact ⟨v53_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 22) eq)⟩
  · exact ⟨v53_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 22) eq)⟩
  · exact ⟨v53_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 22) eq)⟩
theorem ready26 : Ready d ys 26 z26 := ⟨w53,refl26,pass52,pass53⟩
def unit26 : Book 26 1 := leaf fit26 ready26

theorem pass54 : Pass d ys w54 p54 76 := by
  refine ⟨val54, by decide, ?_⟩
  apply nine
  · exact ⟨v54_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v54_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v54_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v54_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v54_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v54_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v54_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v54_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v54_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 76) eq)⟩
theorem pass55 : Pass d ys w55 p55 21 := by
  refine ⟨val55, by decide, ?_⟩
  apply nine
  · exact ⟨v55_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v55_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v55_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v55_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v55_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v55_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 21) eq)⟩
  · exact ⟨v55_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 21) eq)⟩
  · exact ⟨v55_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 21) eq)⟩
  · exact ⟨v55_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 21) eq)⟩
theorem ready27 : Ready d ys 27 z27 := ⟨w55,refl27,pass54,pass55⟩
def unit27 : Book 27 1 := leaf fit27 ready27

def group24 : Book 24 4 := (join (l := 24) (n := 2) (m := 2) (join (l := 24) (n := 1) (m := 1) unit24 unit25) (join (l := 26) (n := 1) (m := 1) unit26 unit27))

end WTAP.Taper.Result
