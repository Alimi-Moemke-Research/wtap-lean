module

public import Taper.Scan

@[expose] public section
namespace WTAP.Taper
open BinaryEnvelope.Packed

def Exam (d : Params) (y w : Nat) (e : Edge) : Prop := ∃ a : Nat, scan d y w e a = true

def Band (d : Params) (y w p H l n : Nat) : Prop :=
  ∀ m : Nat, l ≤ m → m < l+n →
    (0 < m → Exam d y w (vert d y p m)) ∧ (m < H → Exam d y w (slant d y p m))

def batch (d : Params) (y w p H l n : Nat) (a b : Nat → Nat) : Bool :=
  allRows (fun i =>
    let m := l+i
    (Nat.beq m 0 || scan d y w (vert d y p m) (a i)) &&
    (Nat.ble H m || scan d y w (slant d y p m) (b i))) n

theorem batch_ok {d : Params} {y w p H l n : Nat} {a b : Nat → Nat}
    (h : batch d y w p H l n a b = true) : Band d y w p H l n := by
  intro m hm hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨hv,hs⟩ := Bool.and_eq_true_iff.mp (allRows_sound h i (by omega))
  constructor
  · intro hi
    refine ⟨a i,?_⟩
    exact (Bool.or_eq_true_iff.mp hv).resolve_left (by simp [Nat.beq_eq]; omega)
  · intro hi
    refine ⟨b i,?_⟩
    exact (Bool.or_eq_true_iff.mp hs).resolve_left (by simp [Nat.ble_eq]; omega)

theorem joinBand {d : Params} {y w p H l n k : Nat}
    (h : Band d y w p H l n) (h' : Band d y w p H (l+n) k) : Band d y w p H l (n+k) := by
  intro m hm hn
  by_cases he : m < l+n
  · exact h m hm he
  · exact h' m (by omega) (by omega)

def Tested (d : Params) (y w p L H : Nat) : Prop :=
  ∀ m : Nat, L ≤ m → m < H →
    (0 < m → Exam d y w (vert d y p m)) ∧
    Exam d y w (vert d y p (m+1)) ∧ Exam d y w (slant d y p m)

theorem tested_of_band {d : Params} {y w p H l : Nat}
    (h : Band d y w p H l (H+1-l)) : Tested d y w p l H := by
  intro m hl hm
  have hh := h m hl (by omega)
  exact ⟨hh.1,(h (m+1) (by omega) (by omega)).1 (by omega),hh.2 hm⟩

theorem tested_empty {d : Params} {y w p H l : Nat} (h : H ≤ l) : Tested d y w p l H := by
  intro m hl hm
  omega
end WTAP.Taper
