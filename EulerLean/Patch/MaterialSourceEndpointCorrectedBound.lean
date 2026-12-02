/-
Actual source-data closure of the ORIGINAL corrected patch bound,
source PDF26/86--87. One global compact exterior and the legitimate
provisional carrier derive all original forcing sums and coefficient
limits. The same RLF/sample-profile subsequence then closes the SAME
corrected norm cap, without loss from a triangle estimate. No forcing
continuity/summability, endpoint graph or prescribed moment limit is
supplied. The sample cap is the actual stopped-set bound to be closed.
-/
import EulerLean.Patch.MaterialEndpointCorrectedBound
import EulerLean.Patch.MaterialGlobalForcing

noncomputable section
namespace EulerLean.Patch.MaterialSourceEndpointCorrectedBound
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier
open WienerSlowPhysicalEvolution
open scoped Topology
local notation "E"=>Space ℤ

theorem source_at_limit {ρ κ η M H τ:ℝ} (hρ:0<ρ) (hrk:ρ<κ) (hη:0<η) (hM:M≤1/1024) (hH:0<H)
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
    {V:ℝ→Plane→Plane} {U:Set (ℝ×Plane)} (hU:IsOpen U)
    (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hDiv:∀p∈U,LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap=0)
    (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    (hTube:∀t∈Icc (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) R,(t,x)∈U)
    (hA:∀t∈Ioo (0:ℝ) H,∀z∈Metric.sphere (0:Plane) R,
      ‖fderiv ℝ (V t) (MaterialDiskForcingTime.firstMoment μ t+z)‖≤A)
    (hσmax:∀n,κn n≤1/4)
    (hQ:∀n,wienerNorm (κn n) 1 (CircularForcingCorrection.state ε
      (coefficients (weight (κn n) 1) (g n)) (MaterialDiskForcingTime.forcing η V μ (ts n/η^2)))≤Qcap):
    ∃G:E,‖G‖≤M ∧ WienerReality.reality G=G ∧ WienerProjections.low G=0 ∧
      μ τ=ᵐ[volume] initialDensity (hρ.trans hrk).le η (∫y:Plane,μ τ y • y) G ∧
      Summable (fun m=>weight κ 1 m*‖CircularForcingCorrection.state ε
        (coefficients (weight κ 1) G) (MaterialDiskForcingTime.forcing η V μ (τ/η^2)) m‖) ∧
      wienerNorm κ 1 (CircularForcingCorrection.state ε (coefficients (weight κ 1) G)
        (MaterialDiskForcingTime.forcing η V μ (τ/η^2)))≤Qcap :=by
  have hsq:0<η^2:=sq_pos_of_pos hη
  have hClock:η^2*(H/η^2)=H:=mul_div_cancel₀ _ (pow_ne_zero 2 hη.ne')
  have hData:=MaterialGlobalForcing.exists_data (div_pos hH hsq) hη hR hRtag hηR
    (by simpa only [hClock] using hflow) (by simpa only [hClock] using htransport)
    h1 hTop hmass (by simpa only [hClock] using hCarrier) hU hV hDiv hCurl
    (by simpa only [hClock] using hTube) (by simpa only [hClock] using hA)
  simp only [hClock] at hData
  obtain ⟨_,_,Pe,N,_,_,_,_,_,_,_,hPhysical,hForce⟩:=hData
  have hFast (t:ℝ) (ht:t∈Icc (0:ℝ) H):t/η^2∈Icc (0:ℝ) (H/η^2):=
    ⟨div_nonneg ht.1 hsq.le,div_le_div_of_nonneg_right ht.2 hsq.le⟩
  have hForceSum (n:ℕ):Summable (fun m=>weight (κn n) 1 m*
      ‖MaterialDiskForcingTime.forcing η V μ (ts n/η^2) m‖):=
    (hForce (κn n) (hσmax n) (ts n/η^2) (hFast (ts n) (hts n))).1
  have hForceLimit (m:ℤ):Tendsto (fun n=>MaterialDiskForcingTime.forcing η V μ (ts n/η^2) m)
      atTop (𝓝 (MaterialDiskForcingTime.forcing η V μ (τ/η^2) m)):=by
    have hh:=(hPhysical m τ hτ).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hlim,Eventually.of_forall hts⟩)
    simpa only [Function.comp_def] using hh
  exact MaterialEndpointCorrectedBound.at_limit hρ hrk hη hM hflow htransport h1 hTop hmass
    hτ hts hlim hκn g hNorm hReal hHigh hProfiles hε hForceSum hForceLimit hQ

end EulerLean.Patch.MaterialSourceEndpointCorrectedBound
