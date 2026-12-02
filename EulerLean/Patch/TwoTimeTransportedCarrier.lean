import EulerLean.Euler.BackwardRegularFlow
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Actual two-time essential carrier motion

Source Section4 endpoint-extension prerequisite. Genuine bounded speed of
one original interval RLF gives a common-label Lipschitz estimate. Exact
transport at BOTH queried times and actual measure preservation transfer
an arbitrary essential carrier at one time to its physical-speed closed
thickening at the other time, in either time direction. No positivity,
pointwise support, current compactness, new flow or future geometry is
assumed. Spatial exceptional sets may depend on the queried time.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TwoTimeTransportedCarrier
open Set Filter MeasureTheory
open scoped Topology

theorem carrier_at {T U : ℝ} (hT : 0≤T) (hU : 0≤U)
    {u X Y : ℝ→Plane→Plane}
    (hf : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (hspeed : ∀ᵐ p ∂(((volume:Measure ℝ).restrict (Icc 0 T)).prod volume), ‖u p.1 p.2‖≤U)
    {μ : ℝ→Plane→ℝ} {μ₀ : Plane→ℝ} (htr : Flow.ExactTransportOn T μ μ₀ X)
    {s t : ℝ} (hs : s∈Icc (0:ℝ) T) (ht : t∈Icc (0:ℝ) T)
    {K : Set Plane} (hK : ∀ᵐ x ∂(volume:Measure Plane), x∉K → μ s x=0) :
    ∀ᵐ x ∂(volume:Measure Plane), x∉Metric.cthickening (U*|t-s|) K → μ t x=0 := by
  have hLip:=Euler.BackwardRegularFlow.trajectories_lipschitz hT hU hf hspeed
  have hLabel : ∀ᵐ a ∂(volume:Measure Plane),
      X t a∉Metric.cthickening (U*|t-s|) K → μ t (X t a)=0 := by
    filter_upwards [hLip,htr s hs,htr t ht,
      (hf.inverse_at s hs).measurePreserving.quasiMeasurePreserving.ae hK] with a ha hsa hta hca
    intro hout
    by_contra hn
    have hIn : X s a∈K := by
      by_contra hnot
      exact hn (hta.trans ((hsa.symm).trans (hca hnot)))
    apply hout
    apply Metric.mem_cthickening_of_dist_le _ (X s a) _ K hIn
    simpa only [Real.coe_toNNReal _ hU,Real.dist_eq] using
      (lipschitzOnWith_iff_dist_le_mul.mp ha t ht s hs)
  have hInv:=(hf.inverse_at t ht)
  filter_upwards [hInv.inverse_measurePreserving.quasiMeasurePreserving.ae hLabel,
    hInv.right_inverse_ae] with x hx hi
  simpa only [hi] using hx

end EulerLean.Patch.TwoTimeTransportedCarrier
