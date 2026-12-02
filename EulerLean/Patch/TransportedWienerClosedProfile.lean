import EulerLean.Patch.WienerClosedProfile
import EulerLean.Patch.TransportedCarrierLimit

/-!
# Endpoint analytic profile from the actual transported tag

Source PDF86--87. The SAME RLF and exact transport derive every current
L1/top class and strong L1 limit. Sampled actual profiles give their true
centered 2eta carriers before the transported-carrier limit derives
endpoint moment integrability and centroid convergence. Available-strip
compactness constructs the endpoint profile of the ORIGINAL density.

The SAME strict subsequence and ALL physical-mode limits are retained.
They allow a later corrected-state finite-sum limit to preserve the
forcing cancellation, rather than using only a raw graph norm cap.
No speed, joint representative, global center/graph continuity, density
limit certificate, endpoint profile or current-norm oracle is input.
-/

noncomputable section
namespace EulerLean.Patch.TransportedWienerClosedProfile
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerSlowPhysicalEvolution
open scoped Topology
local notation "E"=>Space ℤ

/-- Actual original-flow closure, including endpoints, retaining the
sample-profile subsequence and every physical coefficient limit. -/
theorem at_limit {ρ κ η M H τ:ℝ} (hρ:0<ρ) (hrk:ρ<κ) (hη:0<η) (hM:M≤1/1024)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn H μ μ₀ X)
    (h1:MemLp μ₀ 1 volume) (hTop:MemLp μ₀ ⊤ volume) (hmass:(∫x:Plane,μ₀ x)=1)
    (hτ:τ∈Icc (0:ℝ) H) {ts:ℕ→ℝ} (hts:∀n,ts n∈Icc (0:ℝ) H) (hlim:Tendsto ts atTop (𝓝 τ))
    {κn:ℕ→ℝ} (hκn:∀n,κ≤κn n) (g:ℕ→E) (hNorm:∀n,‖g n‖≤M)
    (hReal:∀n,WienerReality.reality (g n)=g n) (hHigh:∀n,WienerProjections.low (g n)=0)
    (hProfiles:∀n,μ (ts n)=ᵐ[volume] initialDensity ((hρ.trans hrk).le.trans (hκn n)) η
      (∫y:Plane,μ (ts n) y • y) (g n)):
    Integrable (fun x:Plane=>μ τ x • x) volume ∧
      Tendsto (fun n=>∫y:Plane,μ (ts n) y • y) atTop (𝓝 (∫y:Plane,μ τ y • y)) ∧
      ∃G:E,‖G‖≤M ∧ WienerReality.reality G=G ∧ WienerProjections.low G=0 ∧
        μ τ=ᵐ[volume] initialDensity (hρ.trans hrk).le η (∫y:Plane,μ τ y • y) G ∧
        ∃φ:ℕ→ℕ,StrictMono φ ∧ ∀m:ℤ,
          Tendsto (fun n=>coefficients (CircularMultiplier.weight (κn (φ n)) 1) (g (φ n)) m)
            atTop (𝓝 (coefficients (CircularMultiplier.weight κ 1) G m)):=by
  have m1 (t:ℝ) (ht:t∈Icc (0:ℝ) H):MemLp (μ t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htransport h1 t ht).1
  have hs (n:ℕ):∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (∫y:Plane,μ (ts n) y • y) (2*η)→μ (ts n) x=0:=by
    have hProp:=initialDensity_properties ((hρ.trans hrk).le.trans (hκn n)) hη
      (∫y:Plane,μ (ts n) y • y) (g n) ((hNorm n).trans (hM.trans (by norm_num)))
    filter_upwards [hProfiles n] with x hx
    intro hout
    rw [hx]
    exact hProp.2.2.2 x hout
  have hCarrier:=TransportedCarrierLimit.centroid_and_carrier (by positivity : 0≤2*η)
    hflow htransport h1 hTop hmass hτ hts hlim hs
  let tn:ℕ→Icc (0:ℝ) H:=fun n=>⟨ts n,hts n⟩
  let t:Icc (0:ℝ) H:=⟨τ,hτ⟩
  have ht:Tendsto tn atTop (𝓝 t):=tendsto_subtype_rng.mpr hlim
  have hClass:=((Flow.RegularFlowStrongTransport.continuous_toLp_one hflow htransport h1).tendsto t).comp ht
  have hL:Tendsto (fun n=>(m1 (ts n) (hts n)).toLp (μ (ts n))) atTop (𝓝 ((m1 τ hτ).toLp (μ τ))):=by
    simpa only [Function.comp_def,tn,t] using hClass
  let F:ℕ→E:=fun n=>WienerRadiusRestriction.radiusOperator (hκn n) 1 (g n)
  have hF (n:ℕ):‖F n‖≤M:=(WienerChartRadiusCompatibility.norm_radius_le (hκn n) _).trans (hNorm n)
  have hFR (n:ℕ):WienerReality.reality (F n)=F n:=
    WienerChartRadiusCompatibility.preserves_reality (hκn n) _ (hReal n)
  have hFH (n:ℕ):WienerProjections.low (F n)=0:=
    WienerChartRadiusCompatibility.preserves_high (hκn n) _ (hHigh n)
  have hμF (n:ℕ):μ (ts n)=ᵐ[volume] initialDensity (hρ.trans hrk).le η
      (∫y:Plane,μ (ts n) y • y) (F n):=by
    have hd:=initialDensity_radius (hρ.trans hrk).le ((hρ.trans hrk).le.trans (hκn n))
      (hκn n) η (∫y:Plane,μ (ts n) y • y) (g n) ((hNorm n).trans (hM.trans (by norm_num)))
    filter_upwards [hProfiles n] with x hx
    change μ (ts n) x=initialDensity (hρ.trans hrk).le η (∫y:Plane,μ (ts n) y • y)
      (WienerRadiusRestriction.radiusOperator (hκn n) 1 (g n)) x
    rw [hd]
    exact hx
  obtain ⟨G,hGn,hGr,hGh,hGμ,φ,hφ,hLower⟩:=WienerClosedProfile.exists_profile hρ hrk hη hM F hF hFR hFH
    hCarrier.2.1 (fun n=>m1 (ts n) (hts n)) (m1 τ hτ) hμF hL
  refine ⟨hCarrier.1,hCarrier.2.1,G,hGn,hGr,hGh,hGμ,φ,hφ,?_⟩
  intro m
  have hh:=((coefficientCLM (CircularMultiplier.weight ρ 1) m).continuous.tendsto
    (WienerRadiusRestriction.radiusOperator hrk.le 1 G)).comp hLower
  change Tendsto (fun n=>coefficients (CircularMultiplier.weight ρ 1)
    (WienerRadiusRestriction.radiusOperator hrk.le 1 (F (φ n))) m) atTop
    (𝓝 (coefficients (CircularMultiplier.weight ρ 1) (WienerRadiusRestriction.radiusOperator hrk.le 1 G) m)) at hh
  simpa only [WienerRadiusRestriction.physical_coefficients_radiusOperator,F] using hh

end EulerLean.Patch.TransportedWienerClosedProfile
