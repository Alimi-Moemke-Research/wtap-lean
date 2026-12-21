module

public import Taper.Book
public import Taper.Block0
public import Taper.Block1
public import Taper.Block2
public import Taper.Block3

@[expose] public section

namespace WTAP.Taper.Result
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem pass0 : Pass d ys w0 p0 49 := by
  refine ⟨val0, by decide, ?_⟩
  apply nine
  · exact ⟨v0_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v0_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v0_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v0_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v0_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v0_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v0_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v0_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v0_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 49) eq)⟩
theorem pass1 : Pass d ys w1 p1 48 := by
  refine ⟨val1, by decide, ?_⟩
  apply nine
  · exact ⟨v1_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v1_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v1_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v1_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v1_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v1_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v1_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v1_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v1_8,fun _ => lone1_8⟩
theorem ready0 : Ready d ys 0 z0 := ⟨w1,refl0,pass0,pass1⟩
def unit0 : Book 0 1 := leaf fit0 ready0

theorem pass2 : Pass d ys w2 p2 50 := by
  refine ⟨val2, by decide, ?_⟩
  apply nine
  · exact ⟨v2_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v2_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v2_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v2_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v2_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v2_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v2_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v2_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v2_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 50) eq)⟩
theorem pass3 : Pass d ys w3 p3 47 := by
  refine ⟨val3, by decide, ?_⟩
  apply nine
  · exact ⟨v3_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v3_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v3_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v3_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v3_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v3_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v3_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v3_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 47) eq)⟩
  · exact ⟨v3_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 47) eq)⟩
theorem ready1 : Ready d ys 1 z1 := ⟨w3,refl1,pass2,pass3⟩
def unit1 : Book 1 1 := leaf fit1 ready1

theorem pass4 : Pass d ys w4 p4 51 := by
  refine ⟨val4, by decide, ?_⟩
  apply nine
  · exact ⟨v4_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v4_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v4_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v4_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v4_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v4_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v4_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v4_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v4_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 51) eq)⟩
theorem pass5 : Pass d ys w5 p5 46 := by
  refine ⟨val5, by decide, ?_⟩
  apply nine
  · exact ⟨v5_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v5_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v5_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v5_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v5_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v5_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v5_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v5_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 46) eq)⟩
  · exact ⟨v5_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 46) eq)⟩
theorem ready2 : Ready d ys 2 z2 := ⟨w5,refl2,pass4,pass5⟩
def unit2 : Book 2 1 := leaf fit2 ready2

theorem pass6 : Pass d ys w6 p6 52 := by
  refine ⟨val6, by decide, ?_⟩
  apply nine
  · exact ⟨v6_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v6_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v6_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v6_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v6_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v6_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v6_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v6_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 48) eq)⟩
  · exact ⟨v6_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 52) eq)⟩
theorem pass7 : Pass d ys w7 p7 45 := by
  refine ⟨val7, by decide, ?_⟩
  apply nine
  · exact ⟨v7_0,fun eq => False.elim ((by decide : ¬ (0 : Nat) = 3) eq)⟩
  · exact ⟨v7_1,fun eq => False.elim ((by decide : ¬ (3 : Nat) = 6) eq)⟩
  · exact ⟨v7_2,fun eq => False.elim ((by decide : ¬ (6 : Nat) = 9) eq)⟩
  · exact ⟨v7_3,fun eq => False.elim ((by decide : ¬ (9 : Nat) = 12) eq)⟩
  · exact ⟨v7_4,fun eq => False.elim ((by decide : ¬ (12 : Nat) = 18) eq)⟩
  · exact ⟨v7_5,fun eq => False.elim ((by decide : ¬ (18 : Nat) = 24) eq)⟩
  · exact ⟨v7_6,fun eq => False.elim ((by decide : ¬ (24 : Nat) = 36) eq)⟩
  · exact ⟨v7_7,fun eq => False.elim ((by decide : ¬ (36 : Nat) = 45) eq)⟩
  · exact ⟨v7_8,fun eq => False.elim ((by decide : ¬ (48 : Nat) = 45) eq)⟩
theorem ready3 : Ready d ys 3 z3 := ⟨w7,refl3,pass6,pass7⟩
def unit3 : Book 3 1 := leaf fit3 ready3

def group0 : Book 0 4 := (join (l := 0) (n := 2) (m := 2) (join (l := 0) (n := 1) (m := 1) unit0 unit1) (join (l := 2) (n := 1) (m := 1) unit2 unit3))

end WTAP.Taper.Result
