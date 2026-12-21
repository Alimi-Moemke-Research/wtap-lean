module

public import Taper.Mix

@[expose] public section

/-!
# A single supporting line certifies a drop test

The line of slope −v through (j,Y(j)) supplies a lower bound for all
targets. If the threshold is at most Y(j), use j as an anchor. Otherwise
an anchor r with Y(r) ≤ s suffices provided the upper value s at r is
at most p above the supporting line. Convexity controls every source to
the right of the anchor.
-/

noncomputable section
namespace WTAP.Taper

theorem goodPoint {Y : ℝ → ℝ} {s v p j : ℝ}
    (hcv : ConvexOn ℝ (Set.Icc (0:ℝ) 1) Y) (hv : 0 ≤ v) (hp : 0 ≤ p)
    (hj : j ∈ Set.Icc (0:ℝ) 1)
    (hsup : ∀ u ∈ Set.Icc (0:ℝ) 1, Y j - (u-j)*v ≤ Y u)
    (hs : s ≤ Y j ∨ ∃ r ∈ Set.Icc (0:ℝ) 1, Y r ≤ s ∧ s+v*r ≤ Y j+v*j+p) :
    Good Y s v p := by
  obtain ⟨r,hr,ha,hb⟩ : ∃ r ∈ Set.Icc (0:ℝ) 1,
      s+v*r ≤ Y j+v*j+p ∧ Y r+v*r ≤ Y j+v*j+p := by
    rcases hs with h|⟨r,hr,hle,h⟩
    · exact ⟨j,hj,by linarith only [h,hp],by linarith only [hp]⟩
    · exact ⟨r,hr,h,by linarith only [h,hle]⟩
  refine ⟨hp,?_⟩
  intro x hx u hu hy
  have ht := hsup u ⟨hx.1.trans hu.1,hu.2⟩
  rcases le_total x r with h|h
  · linarith only [hy,ha,ht,mul_le_mul_of_nonneg_left h hv]
  · exact inside hcv hr.1 h hu.1 hu.2 hp (by linarith only [hb,ht])

end WTAP.Taper
end
