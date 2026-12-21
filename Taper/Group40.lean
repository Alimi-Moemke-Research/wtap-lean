module

public import Taper.Book
public import Taper.Block40
public import Taper.Block41
public import Taper.Block42
public import Taper.Block43

@[expose] public section

namespace WTAP.Taper.Result
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem pass80 : Pass d ys w80 p80 89 := by
  refine ⟨val80, by decide, ?_⟩
  apply nine
  · exact ⟨v80_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v80_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v80_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v80_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v80_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v80_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v80_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v80_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v80_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 89) eq)⟩
theorem pass81 : Pass d ys w81 p81 8 := by
  refine ⟨val81, by decide, ?_⟩
  apply nine
  · exact ⟨v81_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v81_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v81_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 8) eq)⟩
  · exact ⟨v81_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 8) eq)⟩
  · exact ⟨v81_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 8) eq)⟩
  · exact ⟨v81_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 8) eq)⟩
  · exact ⟨v81_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 8) eq)⟩
  · exact ⟨v81_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 8) eq)⟩
  · exact ⟨v81_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 8) eq)⟩
theorem ready40 : Ready d ys 40 z40 := ⟨w81,refl40,pass80,pass81⟩
def unit40 : Book 40 1 := leaf fit40 ready40

theorem pass82 : Pass d ys w82 p82 90 := by
  refine ⟨val82, by decide, ?_⟩
  apply nine
  · exact ⟨v82_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v82_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v82_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v82_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v82_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v82_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v82_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v82_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v82_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 90) eq)⟩
theorem pass83 : Pass d ys w83 p83 7 := by
  refine ⟨val83, by decide, ?_⟩
  apply nine
  · exact ⟨v83_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v83_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v83_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 7) eq)⟩
  · exact ⟨v83_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 7) eq)⟩
  · exact ⟨v83_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 7) eq)⟩
  · exact ⟨v83_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 7) eq)⟩
  · exact ⟨v83_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 7) eq)⟩
  · exact ⟨v83_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 7) eq)⟩
  · exact ⟨v83_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 7) eq)⟩
theorem ready41 : Ready d ys 41 z41 := ⟨w83,refl41,pass82,pass83⟩
def unit41 : Book 41 1 := leaf fit41 ready41

theorem pass84 : Pass d ys w84 p84 91 := by
  refine ⟨val84, by decide, ?_⟩
  apply nine
  · exact ⟨v84_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v84_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v84_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v84_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v84_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v84_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v84_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v84_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v84_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 91) eq)⟩
theorem pass85 : Pass d ys w85 p85 6 := by
  refine ⟨val85, by decide, ?_⟩
  apply nine
  · exact ⟨v85_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v85_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v85_2,fun _ => lone85_2⟩
  · exact ⟨v85_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 6) eq)⟩
  · exact ⟨v85_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 6) eq)⟩
  · exact ⟨v85_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 6) eq)⟩
  · exact ⟨v85_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 6) eq)⟩
  · exact ⟨v85_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 6) eq)⟩
  · exact ⟨v85_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 6) eq)⟩
theorem ready42 : Ready d ys 42 z42 := ⟨w85,refl42,pass84,pass85⟩
def unit42 : Book 42 1 := leaf fit42 ready42

theorem pass86 : Pass d ys w86 p86 92 := by
  refine ⟨val86, by decide, ?_⟩
  apply nine
  · exact ⟨v86_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v86_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v86_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v86_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v86_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v86_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v86_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v86_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v86_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 92) eq)⟩
theorem pass87 : Pass d ys w87 p87 5 := by
  refine ⟨val87, by decide, ?_⟩
  apply nine
  · exact ⟨v87_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v87_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 5) eq)⟩
  · exact ⟨v87_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 5) eq)⟩
  · exact ⟨v87_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 5) eq)⟩
  · exact ⟨v87_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 5) eq)⟩
  · exact ⟨v87_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 5) eq)⟩
  · exact ⟨v87_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 5) eq)⟩
  · exact ⟨v87_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 5) eq)⟩
  · exact ⟨v87_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 5) eq)⟩
theorem ready43 : Ready d ys 43 z43 := ⟨w87,refl43,pass86,pass87⟩
def unit43 : Book 43 1 := leaf fit43 ready43

def group40 : Book 40 4 := (join (l := 40) (n := 2) (m := 2) (join (l := 40) (n := 1) (m := 1) unit40 unit41) (join (l := 42) (n := 1) (m := 1) unit42 unit43))

end WTAP.Taper.Result
