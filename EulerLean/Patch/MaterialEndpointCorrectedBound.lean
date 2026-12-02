/-
Closing the ORIGINAL corrected bound at a transported profile endpoint,
source PDF86--87. The actual RLF/profile compactness retains ONE strict
subsequence and its physical coefficient limit. True original forcing
coefficient limits are added BEFORE the finite-sum bound is passed to
the endpoint. Actual weighted sums precede that limit. This preserves
cancellation in g+L^{-1}f and the same Q cap; a raw graph triangle bound
would lose that cap. Forcing membership/limits remain explicit analytic
inputs for the source-data forcing construction to discharge.
-/
import EulerLean.Patch.TransportedWienerClosedProfile
import EulerLean.Patch.WienerVaryingRadiusClosedBound
import EulerLean.Patch.MaterialCorrectedDynamics

noncomputable section
namespace EulerLean.Patch.MaterialEndpointCorrectedBound
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier
open WienerSlowPhysicalEvolution
open scoped Topology
local notation "E"=>Space ℤ

theorem at_limit {ρ κ η M H τ:ℝ} (hρ:0<ρ) (hrk:ρ<κ) (hη:0<η) (hM:M≤1/1024)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn H μ μ₀ X)
    (h1:MemLp μ₀ 1 volume) (hTop:MemLp μ₀ ⊤ volume) (hmass:(∫x:Plane,μ₀ x)=1)
    (hτ:τ∈Icc (0:ℝ) H) {ts:ℕ→ℝ} (hts:∀n,ts n∈Icc (0:ℝ) H) (hlim:Tendsto ts atTop (𝓝 τ))
    {κn:ℕ→ℝ} (hκn:∀n,κ≤κn n) (g:ℕ→E) (hNorm:∀n,‖g n‖≤M)
    (hReal:∀n,WienerReality.reality (g n)=g n) (hHigh:∀n,WienerProjections.low (g n)=0)
    (hProfiles:∀n,μ (ts n)=ᵐ[volume] initialDensity ((hρ.trans hrk).le.trans (hκn n)) η
      (∫y:Plane,μ (ts n) y • y) (g n))
    {ε Qcap:ℝ} (hε:ε^2=1) {V:ℝ→Plane→Plane}
    (hForceSum:∀n,Summable (fun m=>weight (κn n) 1 m*
      ‖MaterialDiskForcingTime.forcing η V μ (ts n/η^2) m‖))
    (hForceLimit:∀m:ℤ,Tendsto (fun n=>MaterialDiskForcingTime.forcing η V μ (ts n/η^2) m)
      atTop (𝓝 (MaterialDiskForcingTime.forcing η V μ (τ/η^2) m)))
    (hQ:∀n,wienerNorm (κn n) 1 (CircularForcingCorrection.state ε
      (coefficients (weight (κn n) 1) (g n)) (MaterialDiskForcingTime.forcing η V μ (ts n/η^2)))≤Qcap):
    ∃G:E,‖G‖≤M ∧ WienerReality.reality G=G ∧ WienerProjections.low G=0 ∧
      μ τ=ᵐ[volume] initialDensity (hρ.trans hrk).le η (∫y:Plane,μ τ y • y) G ∧
      Summable (fun m=>weight κ 1 m*‖CircularForcingCorrection.state ε
        (coefficients (weight κ 1) G) (MaterialDiskForcingTime.forcing η V μ (τ/η^2)) m‖) ∧
      wienerNorm κ 1 (CircularForcingCorrection.state ε (coefficients (weight κ 1) G)
        (MaterialDiskForcingTime.forcing η V μ (τ/η^2)))≤Qcap:=by
  obtain ⟨_,_,G,hGn,hGr,hGh,hGP,φ,hφ,hCoeff⟩:=TransportedWienerClosedProfile.at_limit hρ hrk hη hM
    hflow htransport h1 hTop hmass hτ hts hlim hκn g hNorm hReal hHigh hProfiles
  let z:ℕ→ℤ→ℂ:=fun n=>CircularForcingCorrection.state ε (coefficients (weight (κn n) 1) (g n))
    (MaterialDiskForcingTime.forcing η V μ (ts n/η^2))
  let Z:ℤ→ℂ:=CircularForcingCorrection.state ε (coefficients (weight κ 1) G)
    (MaterialDiskForcingTime.forcing η V μ (τ/η^2))
  have hSum (n:ℕ):Summable (fun m=>weight (κn n) 1 m*‖z n m‖):=
    (WienerLogDifference.weighted_add (weight (κn n) 1) (fun m=>(weight_pos _ _ m).le)
      (coefficients (weight (κn n) 1) (g n)) (inverse ε (MaterialDiskForcingTime.forcing η V μ (ts n/η^2)))
      (summable_coefficients (weight_pos (κn n) 1) (g n)) (inverse_gain hε _ (hForceSum n)).1).1
  have hInv (m:ℤ):Tendsto (fun n=>inverse ε (MaterialDiskForcingTime.forcing η V μ (ts n/η^2)) m)
      atTop (𝓝 (inverse ε (MaterialDiskForcingTime.forcing η V μ (τ/η^2)) m)):=by
    by_cases hm:2≤|(m:ℝ)|
    · simpa only [inverse,if_pos hm] using (hForceLimit m).div_const (frequency ε m)
    · simp only [inverse,if_neg hm]
      exact tendsto_const_nhds
  have hZ (m:ℤ):Tendsto (fun n=>z (φ n) m) atTop (𝓝 (Z m)):=
    (hCoeff m).add ((hInv m).comp hφ.tendsto_atTop)
  have hClosed:=WienerVaryingRadiusClosedBound.limit_bound 1 (fun n=>hκn (φ n))
    (fun n=>hSum (φ n)) (fun n=>hQ (φ n)) hZ
  exact ⟨G,hGn,hGr,hGh,hGP,hClosed⟩

end EulerLean.Patch.MaterialEndpointCorrectedBound
