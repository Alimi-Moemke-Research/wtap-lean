module

public import Taper.Checks
public import Taper.Final

@[expose] public section

namespace WTAP.Taper.Result
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


theorem nine {F : Fin 9 → Prop} (h0 : F 0) (h1 : F 1) (h2 : F 2) (h3 : F 3)
    (h4 : F 4) (h5 : F 5) (h6 : F 6) (h7 : F 7) (h8 : F 8) : ∀ i, F i := by
  rintro ⟨i,hi⟩
  have he : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8

def Book (l n : Nat) :=
  ∀ b : Nat, l ≤ b → b < l+n → {z : Profile // good d b z = true ∧ Ready d ys b z}

def leaf {b : Nat} {z : Profile} (h : good d b z = true) (hr : Ready d ys b z) : Book b 1 :=
  fun i hl hu => ⟨z,by rw [show i=b by omega]; exact ⟨h,hr⟩⟩

def join {l n m : Nat} (a : Book l n) (b : Book (l+n) m) : Book l (n+m) :=
  fun i hl hu => if h : i < l+n then a i hl h else b i (by omega) (by omega)

def profiles (book : Book 0 d.B) : All d :=
  fun b hb he => ⟨(book b hb he).val, (book b hb he).property.1⟩

theorem done (book : Book 0 d.B) : BinaryExpansion.BinaryRounding (make d (profiles book) ys).factor :=
  complete (ps := profiles book) basic limits curves (fun b hb => (book b (Nat.zero_le _) (by simpa using hb)).property.2)


end WTAP.Taper.Result
