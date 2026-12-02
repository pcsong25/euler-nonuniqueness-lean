import EulerLean.Foundation.ContinuousSupportStop
import Mathlib.Topology.Order.Lattice

/-!
# One genuine stopping argument for two simultaneous bounds

Source: the simultaneous support/separation bootstrap in Section7.2.
The normalized maximum puts BOTH continuous quantities on the SAME
stopped interval. The actual first contact is derived by the proved IVT
and compact-minimum theorem. An improvement on every such interval
excludes contact; no separate crossing or phase selection is assumed.
Applications must prove the two continuous quantities and both actual
PDE improvements before using this purely topological closure.
-/

namespace EulerLean.CoupledSupportStop

open Set

noncomputable def monitor (f g : ℝ → ℝ) (R K t : ℝ) : ℝ := max (f t / R) (g t / K)

theorem lt_of_stopped_improvement {f g : ℝ → ℝ} {T R K : ℝ}
    (hT : 0 ≤ T) (hR : 0 < R) (hK : 0 < K)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hf0 : f 0 < R) (hg0 : g 0 < K)
    (himprove : ∀ S ∈ Ioc (0 : ℝ) T,
      (∀ t ∈ Icc (0 : ℝ) S, f t ≤ R ∧ g t ≤ K) →
        f S ≤ R / 2 ∧ g S ≤ K / 2) :
    ∀ t ∈ Icc (0 : ℝ) T, f t < R ∧ g t < K := by
  have hc : ContinuousOn (monitor f g R K) (Icc 0 T) :=
    (hf.div_const R).sup (hg.div_const K)
  have hzero : monitor f g R K 0 < 1 :=
    max_lt_iff.mpr ⟨(div_lt_one hR).mpr hf0, (div_lt_one hK).mpr hg0⟩
  have hm : ∀ t ∈ Icc (0 : ℝ) T, monitor f g R K t < 1 :=
    ContinuousSupportStop.lt_of_stopped_improvement hT zero_lt_one hc hzero (by
      intro S hS hs
      have hboth (t : ℝ) (ht : t ∈ Icc (0 : ℝ) S) : f t ≤ R ∧ g t ≤ K := by
        have hb := hs t ht
        exact ⟨(div_le_one hR).mp ((le_max_left _ _).trans hb),
          (div_le_one hK).mp ((le_max_right _ _).trans hb)⟩
      have hh := himprove S hS hboth
      apply max_le
      · apply (div_le_iff₀ hR).mpr
        linarith only [hh.1]
      · apply (div_le_iff₀ hK).mpr
        linarith only [hh.2])
  intro t ht
  have hh := hm t ht
  exact ⟨(div_lt_one hR).mp ((le_max_left _ _).trans_lt hh),
    (div_lt_one hK).mp ((le_max_right _ _).trans_lt hh)⟩

end EulerLean.CoupledSupportStop
