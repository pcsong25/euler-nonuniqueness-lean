import EulerLean.Euler.OsgoodFlow

/-!
# Actual two-time flows depend only on the physical-time field

The selected curves have genuine classical derivatives. Equality of two
fields only on the closed physical slab therefore identifies their actual
two-time maps by the proved anchored ODE uniqueness. Values of the arbitrary
extensions outside that slab are never required to coincide.
-/

noncomputable section

namespace EulerLean.Euler.Osgood

open Set

theorem twoTimeFlow_congr_on_physical_interval {F G : ℝ → Plane → Plane} {U A C : ℝ}
    (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C) (hrange : 2 * U ≤ A)
    (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hG : ContinuousOn (Function.uncurry G) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hspeedF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖F t x‖ ≤ U)
    (hspeedG : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖G t x‖ ≤ U)
    (hmodF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, ‖x - y‖ ≤ A →
      ‖F t x - F t y‖ ≤ C * osgoodModulus A ‖x - y‖)
    (hmodG : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, ‖x - y‖ ≤ A →
      ‖G t x - G t y‖ ≤ C * osgoodModulus A ‖x - y‖)
    (heq : ∀ t ∈ Icc (0 : ℝ) 1, F t = G t)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    twoTimeFlow F t s x = twoTimeFlow G t s x := by
  apply anchoredTrajectory_eq hU hA hC hrange hF hspeedF hmodF hs
    (twoTimeFlow_contDiff hU hA hC hrange hG hspeedG hmodG hs x)
    (twoTimeFlow_diag hU hA hC hrange hG hspeedG hmodG hs x)
  · intro r hr
    rw [heq r hr]
    exact twoTimeFlow_hasDerivAt hU hA hC hrange hG hspeedG hmodG hs hr x
  · exact ht

end EulerLean.Euler.Osgood
