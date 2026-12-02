/-
The actual admissible material patch has TRUE essential support strictly
inside the open disk of radius2eta, source PDF27 after (3.16). The literal
physical chart has radius at most9/8, giving a genuine closed carrier with
strict margin. Actual AE profile equality derives every current Lp and
nonnegativity first; the primary positive-measure support theorem upgrades
the AE carrier to every point of the true support. No representative
pointwise compactness, support improvement or transport is assumed.
-/
import EulerLean.Patch.WienerAdmissiblePrefix
import EulerLean.Patch.SharpRadialCarrier
import EulerLean.Patch.SourceEssentialSupport

noncomputable section
namespace EulerLean.Patch.WienerAdmissibleSupport
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open scoped Topology

theorem support {η ε κ Λ M Q₀ L t:ℝ} (hη:0<η) (hM:M≤1/64)
    {V:ℝ→Plane→Plane} {μ:ℝ→Plane→ℝ}
    (hAd:WienerAdmissiblePrefix.AdmissibleAt η ε κ Λ M Q₀ L V μ t):
    (∀p:ENNReal,MemLp (μ t) p volume) ∧ (∀ᵐx∂(volume:Measure Plane),0≤μ t x) ∧
      SourceEssentialSupport.essentialSupport (μ t)⊆
        Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) (η*(9/8)) ∧
      SourceEssentialSupport.essentialSupport (μ t)⊆
        Metric.ball (MaterialDiskForcingTime.firstMoment μ t) (2*η):=by
  obtain ⟨hσ,G,hNorm,_,_,hProfile,_⟩:=hAd
  have hg:‖G‖≤1/64:=hNorm.trans hM
  have hProps:=WienerSlowPhysicalEvolution.initialDensity_properties hσ hη
    (MaterialDiskForcingTime.firstMoment μ t) G hg
  have hLp (p:ENNReal):MemLp (μ t) p volume:=MemLp.ae_eq hProfile.symm (hProps.1 p)
  have hPositive:∀ᵐx∂(volume:Measure Plane),0≤μ t x:=by
    filter_upwards [hProfile] with x hx
    rw [hx]
    exact hProps.2.2.1 x
  have hCarrier:∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) (η*(9/8))→μ t x=0:=by
    filter_upwards [hProfile] with x hx
    intro hout
    rw [hx]
    exact WienerPhysicalCentroid.physical_carrier hη
      (fun θ=>(SharpRadialCarrier.radius_bounds hσ G hg θ).2)
      (MaterialDiskForcingTime.firstMoment μ t) x hout
  have hSupport:=SourceEssentialSupport.support_subset_closed (hLp 1).aestronglyMeasurable
    Metric.isClosed_closedBall hCarrier
  refine ⟨hLp,hPositive,hSupport,?_⟩
  intro x hx
  have hb:=hSupport hx
  rw [Metric.mem_closedBall] at hb
  rw [Metric.mem_ball]
  exact hb.trans_lt (by nlinarith only [hη])

end EulerLean.Patch.WienerAdmissibleSupport
