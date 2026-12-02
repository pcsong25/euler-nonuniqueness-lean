import EulerLean.Patch.MaterialEndpointCorrectedBound
import EulerLean.Patch.MaterialDiskForcingC0

/-!
# Corrected endpoint budget from genuine original C0 forcing

Source PDF pp.86--87. Original canonical transport and the legitimate
provisional own-centroid carrier give true weighted first integrability
and centroid continuity. Genuine compact angular integration then gives
literal material-force coefficient limits, while actual spatial div/curl
and sphere Jacobian bounds derive positive Fourier summability.

These are PROVED before closing the SAME original corrected array along
the genuine transported-profile subsequence. Inverse-force cancellation
and the original Qcap survive; no raw triangle replacement, forcing
membership/limit oracle, endpoint graph or temporal infinity is supplied.
This closes an actual stopped budget, not a continuation certificate.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialSourceEndpointCorrectedBoundC0
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier
open WienerSlowPhysicalEvolution
open scoped Topology
local notation "E"=>Space ℤ

theorem source_at_limit {ρ κ η M H τ:ℝ} (hρ:0<ρ) (hrk:ρ<κ) (hη:0<η) (hM:M≤1/1024)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn H μ μ₀ X)
    (h1:MemLp μ₀ 1 volume) (hTop:MemLp μ₀ ⊤ volume) (hmass:(∫x:Plane,μ₀ x)=1)
    (hτ:τ∈Icc (0:ℝ) H) {ts:ℕ→ℝ} (hts:∀n,ts n∈Icc (0:ℝ) H) (hlim:Tendsto ts atTop (𝓝 τ))
    {κn:ℕ→ℝ} (hκn:∀n,κ≤κn n) (g:ℕ→E) (hNorm:∀n,‖g n‖≤M)
    (hReal:∀n,WienerReality.reality (g n)=g n) (hHigh:∀n,WienerProjections.low (g n)=0)
    (hProfiles:∀n,μ (ts n)=ᵐ[volume] initialDensity ((hρ.trans hrk).le.trans (hκn n)) η
      (∫y:Plane,μ (ts n) y • y) (g n))
    {ε Qcap R Rtag A:ℝ} (hε:ε^2=1) (hR:0<R) (hRtag:0≤Rtag) (hηR:η≤R/4)
    (hCarrier:∀t∈Icc (0:ℝ) H,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rtag→μ t x=0)
    {V:ℝ→Plane→Plane}
    (hV:ContinuousOn (Function.uncurry V) (Icc (0:ℝ) H ×ˢ univ))
    {U:ℝ→Set Plane} (hU:∀t∈Icc (0:ℝ) H,IsOpen (U t))
    (hDV:∀t∈Icc (0:ℝ) H,DifferentiableOn ℝ (V t) (U t))
    (hDiv:∀t∈Icc (0:ℝ) H,∀x∈U t,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hCurl:∀t∈Icc (0:ℝ) H,∀x∈U t,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    (hBall:∀t∈Icc (0:ℝ) H,Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) R⊆U t)
    (hA:∀t∈Icc (0:ℝ) H,∀x∈Metric.sphere (MaterialDiskForcingTime.firstMoment μ t) R,
      ‖fderiv ℝ (V t) x‖≤A)
    (hσmax:∀n,κn n≤1/4)
    (hQ:∀n,wienerNorm (κn n) 1 (CircularForcingCorrection.state ε
      (coefficients (weight (κn n) 1) (g n)) (MaterialDiskForcingTime.forcing η V μ (ts n/η^2)))≤Qcap):
    ∃G:E,‖G‖≤M ∧ WienerReality.reality G=G ∧ WienerProjections.low G=0 ∧
      μ τ=ᵐ[volume] initialDensity (hρ.trans hrk).le η (∫y:Plane,μ τ y • y) G ∧
      Summable (fun m=>weight κ 1 m*‖CircularForcingCorrection.state ε
        (coefficients (weight κ 1) G) (MaterialDiskForcingTime.forcing η V μ (τ/η^2)) m‖) ∧
      wienerNorm κ 1 (CircularForcingCorrection.state ε (coefficients (weight κ 1) G)
        (MaterialDiskForcingTime.forcing η V μ (τ/η^2)))≤Qcap :=by
  have hData:=MaterialDiskForcingC0.properties hη hR hRtag hηR
    hflow htransport h1 hTop hmass hCarrier hV hU hDV hDiv hCurl hBall hA
  have hForceSum (n:ℕ):Summable (fun m=>weight (κn n) 1 m*
      ‖MaterialDiskForcingTime.forcing η V μ (ts n/η^2) m‖):=
    (hData.2.2.2 (κn n) (hσmax n) (ts n) (hts n)).1
  have hForceLimit (m:ℤ):Tendsto (fun n=>MaterialDiskForcingTime.forcing η V μ (ts n/η^2) m)
      atTop (𝓝 (MaterialDiskForcingTime.forcing η V μ (τ/η^2) m)) :=
    ((hData.2.2.1 m τ hτ).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hlim,Eventually.of_forall hts⟩))
  exact MaterialEndpointCorrectedBound.at_limit hρ hrk hη hM hflow htransport h1 hTop hmass
    hτ hts hlim hκn g hNorm hReal hHigh hProfiles hε hForceSum hForceLimit hQ

end EulerLean.Patch.MaterialSourceEndpointCorrectedBoundC0
