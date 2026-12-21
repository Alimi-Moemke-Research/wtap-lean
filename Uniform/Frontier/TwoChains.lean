module

public import Uniform.Frontier.RealOddCore

@[expose] public section


/-! # Clipped quotas on two chains

For two families of nonnegative height vectors, each totally ordered
pointwise, the pair inequalities characterize feasibility. The proof
eliminates one whole atom at a time by subtracting a clipped height
from every quota. The only operations on the numerical input are
addition, subtraction, minimum and maximum. -/
noncomputable section
namespace WTAP.TwoChains
open Finset
open scoped Classical

variable {Ω I J : Type}

/-- Within each chain, the same comparison holds at all atoms. -/
def Chain (a : I → Ω → ℝ) : Prop :=
  ∀ i k, (∀ o, a i o ≤ a k o) ∨ ∀ o, a k o ≤ a i o

private theorem cross_min {a b c d : ℝ} (hc : c ≤ a) (hd : d ≤ b) :
    min a d + min c b ≤ min a b + min c d := by
  rcases le_total c d with h | h
  · rw [min_eq_left h, min_eq_left (h.trans hd)]
    exact add_le_add (min_le_min le_rfl hd) le_rfl
  · rw [min_eq_right h, min_eq_right (h.trans hc)]
    rw [add_comm]
    exact add_le_add (min_le_min hc le_rfl) le_rfl

private theorem clip_sub {a b s h : ℝ} (hs : 0 ≤ s)
    (lo : min a b - s ≤ h) (hi : h ≤ max a b + s) :
    min a b + h ≤ s + min a h + min b h := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab] at *
    rcases le_total h a with ha | ha
    · rw [min_eq_right ha, min_eq_right (ha.trans hab)]
      linarith
    rw [min_eq_left ha]
    rcases le_total h b with hb | hb
    · rw [min_eq_right hb]
      linarith
    rw [min_eq_left hb]
    linarith
  · rw [min_eq_right hab, max_eq_left hab] at *
    rcases le_total h b with hb | hb
    · rw [min_eq_right hb, min_eq_right (hb.trans hab)]
      linarith
    rw [min_eq_left hb]
    rcases le_total h a with ha | ha
    · rw [min_eq_right ha]
      linarith
    rw [min_eq_left ha]
    linarith

variable [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
/-- Every pair gives an interval for the choice at atom o. The lower
endpoint from any pair is at most every upper endpoint. -/
private theorem interval {a : I → Ω → ℝ} {b : J → Ω → ℝ} (ha : Chain a) (hb : Chain b)
    (o : Ω) (S : Finset Ω) (u : I → ℝ) (v : J → ℝ) (g : ℝ)
    (s : I → J → ℝ)
    (he : ∀ i j, s i j = g + min (a i o) (b j o) +
      (∑ t ∈ S, min (a i t) (b j t)) - u i - v j)
    (hs : ∀ i j, 0 ≤ s i j) (i k : I) (j l : J) :
    min (a i o) (b j o) - s i j ≤ max (a k o) (b l o) + s k l := by
  by_cases h : min (a i o) (b j o) ≤ max (a k o) (b l o)
  · linarith only [h, hs i j, hs k l]
  have lt := lt_of_not_ge h
  have lak : a k o < min (a i o) (b j o) := (le_max_left _ _).trans_lt lt
  have lbl : b l o < min (a i o) (b j o) := (le_max_right _ _).trans_lt lt
  have hki := (ha i k).resolve_left (fun hn => (lak.trans_le (min_le_left _ _)).not_ge (hn o))
  have hlj := (hb j l).resolve_left (fun hn => (lbl.trans_le (min_le_right _ _)).not_ge (hn o))
  have hsum : (∑ t ∈ S, min (a i t) (b l t)) + (∑ t ∈ S, min (a k t) (b j t)) ≤
      (∑ t ∈ S, min (a i t) (b j t)) + (∑ t ∈ S, min (a k t) (b l t)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun t _ => cross_min (hki t) (hlj t)
  have hil := he i l
  have hkj := he k j
  rw [min_eq_right (lbl.trans_le (min_le_left _ _)).le] at hil
  rw [min_eq_left (lak.trans_le (min_le_right _ _)).le] at hkj
  linarith only [hs i l, hs k j, he i j, he k l, hil, hkj, hsum, min_add_max (a k o) (b l o)]


/-- If each chain contains a bottom row of height and quota zero
and a top row demanding the entire budget, the pair inequalities
alone suffice. Every eliminated atom preserves both special rows. -/
private theorem padded {a : I → Ω → ℝ} {b : J → Ω → ℝ}
    (ha : Chain a) (hb : Chain b) (na : ∀ i o, 0 ≤ a i o)
    (i₀ i₁ : I) (j₀ j₁ : J) (a₀ : ∀ o, a i₀ o = 0) (b₀ : ∀ o, b j₀ o = 0)
    (S : Finset Ω) (u : I → ℝ) (v : J → ℝ) (g : ℝ)
    (atop : ∀ o, g ≤ a i₁ o) (btop : ∀ o, g ≤ b j₁ o)
    (u₀ : u i₀ = 0) (v₀ : v j₀ = 0) (u₁ : u i₁ = g) (v₁ : v j₁ = g)
    (pairs : ∀ i j, u i + v j ≤ g + ∑ o ∈ S, min (a i o) (b j o)) :
    ∃ z : Ω → ℝ, (∀ o, 0 ≤ z o) ∧ (∑ o ∈ S, z o) ≤ g ∧
      (∀ i, u i ≤ ∑ o ∈ S, min (z o) (a i o)) ∧
      (∀ j, v j ≤ ∑ o ∈ S, min (z o) (b j o)) := by
  induction S using Finset.induction_on generalizing g u v with
  | empty =>
    simp only [sum_empty, add_zero] at pairs
    refine ⟨fun _ => 0, fun _ => le_rfl, ?_, ?_, ?_⟩
    · simpa [u₀,v₀] using pairs i₀ j₀
    · intro i
      simpa [v₁] using pairs i j₁
    · intro j
      simpa [u₁] using pairs i₁ j
  | @insert o S ho ih =>
    simp only [sum_insert ho, ← add_assoc] at pairs
    let s (i : I) (j : J) := g + min (a i o) (b j o) +
      (∑ t ∈ S, min (a i t) (b j t)) - u i - v j
    have hs (i : I) (j : J) : 0 ≤ s i j := by
      unfold s
      linarith only [pairs i j]
    let low (p : I × J) := min (a p.1 o) (b p.2 o) - s p.1 p.2
    obtain ⟨⟨k,l⟩,_,hmax⟩ := univ.exists_max_image low ⟨(i₀,j₀),mem_univ _⟩
    let h := max (low (k,l)) 0
    have nn : 0 ≤ h := le_max_right _ _
    have hi (i : I) (j : J) : h ≤ max (a i o) (b j o) + s i j :=
      max_le (interval ha hb o S u v g s (fun _ _ => rfl) hs k i l j)
        (add_nonneg ((na i o).trans (le_max_left _ _)) (hs i j))
    have hg : h ≤ g := by
      simpa [s,a₀,b₀,u₀,v₀] using hi i₀ j₀
    let u' (i : I) := u i - min h (a i o)
    let v' (j : J) := v j - min h (b j o)
    have hpair (i : I) (j : J) : u' i + v' j ≤ g-h + ∑ t ∈ S, min (a i t) (b j t) := by
      have hl : min (a i o) (b j o) - s i j ≤ h :=
        (hmax (i,j) (mem_univ _)).trans (le_max_left _ _)
      have hh := clip_sub (hs i j) hl (hi i j)
      rw [min_comm (a i o) h, min_comm (b j o) h] at hh
      unfold s at hh
      unfold u' v'
      linarith only [hh]
    obtain ⟨z,hz,hg',hu,hv⟩ := ih u' v' (g-h)
      (fun t => (sub_le_self _ nn).trans (atop t))
      (fun t => (sub_le_self _ nn).trans (btop t))
      (by simp [u',u₀,a₀,min_eq_right nn]) (by simp [v',v₀,b₀,min_eq_right nn])
      (by simp [u',u₁,min_eq_left (hg.trans (atop o))])
      (by simp [v',v₁,min_eq_left (hg.trans (btop o))]) hpair
    let z' := fun t => if t = o then h else z t
    have hold (t : Ω) (ht : t ∈ S) : z' t = z t :=
      ite_eq_right (by rintro rfl; contradiction)
    have hnew : z' o = h := ite_eq_left rfl
    refine ⟨z',fun t => by unfold z'; split; exact nn; exact hz t,?_,?_,?_⟩
    · rw [sum_insert ho, hnew, sum_congr (s₂ := S) rfl hold]
      linarith only [hg']
    · intro i
      rw [sum_insert ho, hnew, sum_congr (s₂ := S) rfl
        (fun t ht => congrArg (fun y => min y (a i t)) (hold t ht))]
      exact sub_le_iff_le_add'.mp (hu i)
    · intro j
      rw [sum_insert ho, hnew, sum_congr (s₂ := S) rfl
        (fun t ht => congrArg (fun y => min y (b j t)) (hold t ht))]
      exact sub_le_iff_le_add'.mp (hv j)

private def extHeight (a : I → Ω → ℝ) (H : Ω → ℝ) : Option (Option I) → Ω → ℝ
  | none => fun _ => 0
  | some none => H
  | some (some i) => a i

private def extQuota (u : I → ℝ) (g : ℝ) : Option (Option I) → ℝ
  | none => 0
  | some none => g
  | some (some i) => u i

omit [Fintype I] in
private theorem ext_chain {a : I → Ω → ℝ} {H : Ω → ℝ} (ha : Chain a)
    (na : ∀ i o, 0 ≤ a i o) (hh : ∀ o, 0 ≤ H o) (he : ∀ i o, a i o ≤ H o) :
    Chain (extHeight a H) ∧ (∀ i o, 0 ≤ extHeight a H i o) := by
  have hn : ∀ i o, 0 ≤ extHeight a H i o := by
    rintro (_|(_|i))
    · exact fun _ => le_rfl
    · exact hh
    · exact na i
  refine ⟨?_,hn⟩
  rintro (_|(_|i)) (_|(_|j))
  · exact .inl (fun _ => le_rfl)
  · exact .inl hh
  · exact .inl (na j)
  · exact .inr hh
  · exact .inl (fun _ => le_rfl)
  · exact .inr (he j)
  · exact .inr (na i)
  · exact .inl (he i)
  · exact ha i j

variable [Fintype Ω]

/-- Two chains of capped requests can share a single budget if
each request fits and each opposite pair fits after accounting for
the overlap. Heights incorporate the mass of each atom. -/
theorem allocate {a : I → Ω → ℝ} {b : J → Ω → ℝ} {g : ℝ}
    (ha : Chain a) (hb : Chain b) (na : ∀ i o, 0 ≤ a i o) (nb : ∀ j o, 0 ≤ b j o)
    (hg : 0 ≤ g) (u : I → ℝ) (v : J → ℝ)
    (hu : ∀ i, u i ≤ g ∧ u i ≤ ∑ o, a i o)
    (hv : ∀ j, v j ≤ g ∧ v j ≤ ∑ o, b j o)
    (pairs : ∀ i j, u i + v j ≤ g + ∑ o, min (a i o) (b j o)) :
    ∃ z : Ω → ℝ, (∀ o, 0 ≤ z o) ∧ (∑ o, z o) ≤ g ∧
      (∀ i, u i ≤ ∑ o, min (z o) (a i o)) ∧
      (∀ j, v j ≤ ∑ o, min (z o) (b j o)) := by
  cases isEmpty_or_nonempty Ω with
  | inl hempty =>
    exact ⟨fun _ => 0, fun _ => le_rfl, by simpa using hg,
      fun i => by simpa using (hu i).2, fun j => by simpa using (hv j).2⟩
  | inr hne =>
    let H := fun o => g + (∑ i, a i o) + (∑ j, b j o)
    have hna (o : Ω) : 0 ≤ ∑ i, a i o := sum_nonneg fun i _ => na i o
    have hnb (o : Ω) : 0 ≤ ∑ j, b j o := sum_nonneg fun j _ => nb j o
    have hh (o : Ω) : g ≤ H o := (le_add_of_nonneg_right (hna o)).trans
      (le_add_of_nonneg_right (hnb o))
    have ah (i : I) (o : Ω) : a i o ≤ H o :=
      (single_le_sum (f := fun t => a t o) (fun t _ => na t o) (mem_univ i)).trans
        ((le_add_of_nonneg_left hg).trans (le_add_of_nonneg_right (hnb o)))
    have bh (j : J) (o : Ω) : b j o ≤ H o :=
      (single_le_sum (f := fun t => b t o) (fun t _ => nb t o) (mem_univ j)).trans
        (le_add_of_nonneg_left (add_nonneg hg (hna o)))
    have hn (o : Ω) : 0 ≤ H o := hg.trans (hh o)
    obtain ⟨ha',na'⟩ := ext_chain ha na hn ah
    obtain ⟨hb',_⟩ := ext_chain hb nb hn bh
    have pairs' : ∀ i j, extQuota u g i + extQuota v g j ≤
        g + ∑ o, min (extHeight a H i o) (extHeight b H j o) := by
      rintro (_|(_|i)) (_|(_|j))
      · simpa [extQuota,extHeight] using hg
      · simp [extQuota,extHeight, min_eq_left (hn _)]
      · simpa [extQuota,extHeight, min_eq_left (nb _ _)] using (hv j).1
      · simp [extQuota,extHeight, min_eq_right (hn _)]
      · obtain ⟨o⟩ := hne
        have hsum : g ≤ ∑ t, H t :=
          (hh o).trans (single_le_sum (fun t _ => hn t) (mem_univ o))
        simpa [extQuota,extHeight] using hsum
      · simpa [extQuota,extHeight, min_eq_right (bh _ _)] using (hv j).2
      · simpa [extQuota,extHeight, min_eq_right (na _ _)] using (hu i).1
      · simpa [extQuota,extHeight, min_eq_left (ah _ _), add_comm] using (hu i).2
      · exact pairs i j
    obtain ⟨z,hz,hg',hu',hv'⟩ := padded ha' hb' na' none (some none) none (some none)
      (fun _ => rfl) (fun _ => rfl) univ (extQuota u g) (extQuota v g) g
      hh hh rfl rfl rfl rfl pairs'
    exact ⟨z,hz,hg',fun i => hu' (some (some i)),fun j => hv' (some (some j))⟩

#print axioms allocate

end WTAP.TwoChains
end
