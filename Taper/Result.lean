module

public import Taper.Group0
public import Taper.Group4
public import Taper.Group8
public import Taper.Group12
public import Taper.Group16
public import Taper.Group20
public import Taper.Group24
public import Taper.Group28
public import Taper.Group32
public import Taper.Group36
public import Taper.Group40
public import Taper.Group44

@[expose] public section

namespace WTAP.Taper.Result
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def book : Book 0 d.B := (join (l := 0) (n := 24) (m := 24) (join (l := 0) (n := 12) (m := 12) (join (l := 0) (n := 4) (m := 8) group0 (join (l := 4) (n := 4) (m := 4) group4 group8)) (join (l := 12) (n := 4) (m := 8) group12 (join (l := 16) (n := 4) (m := 4) group16 group20))) (join (l := 24) (n := 12) (m := 12) (join (l := 24) (n := 4) (m := 8) group24 (join (l := 28) (n := 4) (m := 4) group28 group32)) (join (l := 36) (n := 4) (m := 8) group36 (join (l := 40) (n := 4) (m := 4) group40 group44))))

theorem rounding : BinaryExpansion.BinaryRounding (185998001/100000000) := by
  have h : (make d (profiles book) ys).factor = (185998001/100000000 : ℝ) := by
    change ((79553131:ℕ) : ℝ)/(100000000:ℕ) + 2*(((53222435:ℕ):ℝ)/(100000000:ℕ)) = _
    norm_num
  rw [← h]
  exact @done book

#print axioms rounding

end WTAP.Taper.Result
