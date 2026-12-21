module

public import Uniform.Frontier.Transducer

@[expose] public section

/-!
Repeated calls need a bound on the new bits in the actual packed
denominator. Start with the denominator in the incoming header, even
when it is not reduced. The output denominator divides that denominator
times a factor controlled solely by the dimensions and support count.
-/
namespace WTAP.Frontier.Codec
open WTAP.Time

def header (x : Tape) := value ((rest x).take (count x))

theorem header_field (d : ℕ) (y : Tape) : header (field d ++ y) = d := by
  rw [header,field,List.append_assoc,rest_unary,count_unary,
    List.take_left' (by simp [word]),value_word (n := d) (k := digits d) Nat.lt_log2_self]

theorem header_serialize (t : Data) : header (serialize t) = common t.2 := by
  rw [serialize,write,List.append_assoc,header_field]

variable {X : Type} [Fintype X] {lab : Fin (Fintype.card X) ≃ X}
    {D : Law X} {d : ℕ} {a : Tape}

theorem header_packed (p : Packed lab D d a) : header a = d := by
  obtain ⟨_,_,_,_,rfl⟩ := p
  rw [List.append_assoc,header_field]

theorem read_grid (p : Packed lab D d a) : OnGrid d (read (Fintype.card X) a).2 := by
  obtain ⟨hd,order,z,hz,rfl⟩ := p
  rw [read_eq (fun i => mask lab (order i).val) z (by simp [mask]) (fun i => (hz i).1)]
  intro q hq
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
  refine ⟨z i,?_⟩
  rw [Int.cast_natCast,mul_comm,div_mul_cancel₀ _ (Nat.cast_pos.mpr hd).ne']

theorem factor_bound : ∃ c e : ℕ, ∀ {B n d : ℕ} {u w : List ℚ},
    OnGrid d u → Chain B u n w →
    ∃ k : ℕ, 0 < k ∧ k ≤ 2 ^ (n * (c * (B+1)^e)) ∧ OnGrid (d*k) w := by
  obtain ⟨c,e,hc⟩ := direction_time.polyBounded_length.exists_le
  refine ⟨2*c,e,?_⟩
  intro B n d u w grid h
  induction h with
  | initial => exact ⟨1,by decide,by simp,by simpa using grid⟩
  | @step n w prev M size wide constant dim pos ih =>
    obtain ⟨k,hp,hs,hg⟩ := ih
    obtain ⟨b,hb,le,next⟩ := pivot_grid M wide constant w dim hg
    refine ⟨k*b,Nat.mul_pos hp hb,?_,by rwa [← Nat.mul_assoc]⟩
    have q : bits (direction M) ≤ c * (B+1)^e :=
      (hc M).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ size) _))
    rw [Nat.succ_mul,pow_add]
    refine Nat.mul_le_mul hs (le.trans (Nat.pow_le_pow_right (by decide) ?_))
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ q

def extraBits (c e l r n : ℕ) :=
  n * (c * (Compress.budget (l+r) n + 1)^e)

/-- No dependence on the incoming denominator in the bit increment.
Applies to any list of fixed-width binary statistics used as incidence rows. -/
theorem run_grid : ∃ c e : ℕ, ∀ {X : Type} [Fintype X]
    {lab : Fin (Fintype.card X) ≃ X} {D : Law X} {d : ℕ} {a : Tape} {rs : List Tape},
    Packed lab D d a → Masks.Sized (Fintype.card X) rs →
    ∃ k : ℕ, 0 < k ∧ k ≤ 2 ^ extraBits c e (Fintype.card X) rs.length D.support.card ∧
      header (run (Fintype.card X,rs,a)) ∣ d*k := by
  obtain ⟨c,e,h⟩ := factor_bound
  refine ⟨c,e,?_⟩
  intro X _ lab D d a rs p hr
  obtain ⟨v⟩ := read_view p
  let l := Fintype.card X
  let u := Masks.add rs (read l a)
  have len : u.1.length = D.support.card := by simp only [u,Masks.add,List.length_map,v.card,l]
  have hw : u.2.length = D.support.card := v.len
  have g : OnGrid d u.2 := read_grid p
  obtain ⟨n,ch⟩ := (Compress.run (l+rs.length) u (Masks.valid_add v.valid rs) u.1.length).chain
  obtain ⟨k,hk,le,hg⟩ := h g ch
  refine ⟨k,hk,?_,?_⟩
  · have hn := (Nat.le_add_left _ _).trans ch.length
    rw [hw] at hn
    rw [len] at le
    exact le.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hn))
  · rw [run_eq p hr,output,header_serialize]
    exact common_min (Nat.mul_pos p.1 hk) hg

theorem run_digits : ∃ c e : ℕ, ∀ {X : Type} [Fintype X]
    {lab : Fin (Fintype.card X) ≃ X} {D : Law X} {d : ℕ} {a : Tape} {rs : List Tape},
    Packed lab D d a → Masks.Sized (Fintype.card X) rs →
    digits (header (run (Fintype.card X,rs,a))) ≤
      digits d + extraBits c e (Fintype.card X) rs.length D.support.card := by
  obtain ⟨c,e,h⟩ := run_grid
  refine ⟨c,e,?_⟩
  intro X _ lab D d a rs p hr
  obtain ⟨k,hk,hb,hd⟩ := h p hr
  have pos := Nat.mul_pos p.1 hk
  have hn := Nat.pos_of_dvd_of_pos hd pos
  apply (Nat.log2_lt hn.ne').mpr
  rw [pow_add]
  exact (Nat.le_of_dvd pos hd).trans_lt
    (Nat.mul_lt_mul_of_lt_of_le Nat.lt_log2_self hb (hk.trans_le hb))

#print axioms run_grid
#print axioms run_digits
end WTAP.Frontier.Codec
