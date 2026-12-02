/-
Actual lower-strip path continuity from pointwise transported profiles,
source PDF86--87 continuation. No continuous graph choice or chart germs
are supplied. Genuine profile carriers give centroid continuity from the
same RLF and initial L1/top data. Actual transport gives strong L1 classes.
Every convergent time sequence then converges to its GIVEN endpoint
profile on the lower strip, by compactness and physical injectivity.
The whole-sequence criterion proves continuity of ANY selected actual
profiles after their genuine radius restrictions. No stronger-strip
continuity, derivative, energy or continuation is asserted.
-/
import EulerLean.Patch.WienerProfileEndpointContinuity
import EulerLean.Patch.TransportedCentroidContinuity

noncomputable section
namespace EulerLean.Patch.TransportedWienerPathContinuity
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerSlowPhysicalEvolution WienerRadiusRestriction
open scoped Topology
local notation "E"=>Space ℤ

theorem continuous_path {ρ κ η M H:ℝ} (hρ:0<ρ) (hrk:ρ<κ) (hη:0<η) (hM:M≤1/1024)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn H μ μ₀ X)
    (h1:MemLp μ₀ 1 volume) (hTop:MemLp μ₀ ⊤ volume) (hmass:(∫x:Plane,μ₀ x)=1)
    {σ:Icc (0:ℝ) H→ℝ} (hκ:∀t,κ≤σ t) (g:Icc (0:ℝ) H→E)
    (hNorm:∀t,‖g t‖≤M) (hReal:∀t,WienerReality.reality (g t)=g t)
    (hHigh:∀t,WienerProjections.low (g t)=0)
    (hProfiles:∀t:Icc (0:ℝ) H,μ t=ᵐ[volume] initialDensity ((hρ.trans hrk).le.trans (hκ t)) η
      (∫y:Plane,μ t y • y) (g t)):
    Continuous (fun t:Icc (0:ℝ) H=>radiusOperator (hrk.le.trans (hκ t)) 1 (g t)) ∧
      Continuous (fun t:Icc (0:ℝ) H=>∫y:Plane,μ t y • y) ∧
      ∀m:ℤ,Continuous (fun t:Icc (0:ℝ) H=>coefficients (weight (σ t) 1) (g t) m):=by
  have hCarrier (t:ℝ) (ht:t∈Icc (0:ℝ) H):∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (∫y:Plane,μ t y • y) (2*η)→μ t x=0:=by
    let a:Icc (0:ℝ) H:=⟨t,ht⟩
    have hp:=initialDensity_properties ((hρ.trans hrk).le.trans (hκ a)) hη
      (∫y:Plane,μ t y • y) (g a) ((hNorm a).trans (hM.trans (by norm_num)))
    filter_upwards [hProfiles a] with x hx
    intro hout
    rw [hx]
    exact hp.2.2.2 x hout
  have hCenter:=TransportedCentroidContinuity.continuous_centroid (by positivity : 0≤2*η)
    hflow htransport h1 hTop hmass hCarrier
  have m1 (t:Icc (0:ℝ) H):MemLp (μ t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htransport h1 t t.property).1
  have hPath:Continuous (fun t:Icc (0:ℝ) H=>radiusOperator (hrk.le.trans (hκ t)) 1 (g t)):=by
    apply continuous_iff_seqContinuous.mpr
    intro ts t hts
    let G:E:=radiusOperator (hκ t) 1 (g t)
    have hGN:‖G‖≤M:=(WienerChartRadiusCompatibility.norm_radius_le (hκ t) _).trans (hNorm t)
    have hGR:=WienerChartRadiusCompatibility.preserves_reality (hκ t) (g t) (hReal t)
    have hGH:=WienerChartRadiusCompatibility.preserves_high (hκ t) (g t) (hHigh t)
    have hGμ:μ t=ᵐ[volume] initialDensity (hρ.trans hrk).le η (∫y:Plane,μ t y • y) G:=by
      have hd:=initialDensity_radius (hρ.trans hrk).le ((hρ.trans hrk).le.trans (hκ t))
        (hκ t) η (∫y:Plane,μ t y • y) (g t) ((hNorm t).trans (hM.trans (by norm_num)))
      filter_upwards [hProfiles t] with x hx
      change μ t x=initialDensity (hρ.trans hrk).le η (∫y:Plane,μ t y • y)
        (radiusOperator (hκ t) 1 (g t)) x
      rw [hd]
      exact hx
    have hClass:=((Flow.RegularFlowStrongTransport.continuous_toLp_one hflow htransport h1).tendsto t).comp hts
    have hL:Tendsto (fun n=>(m1 (ts n)).toLp (μ (ts n))) atTop (𝓝 ((m1 t).toLp (μ t))):=by
      simpa only [Function.comp_def] using hClass
    have hh:=WienerProfileEndpointContinuity.tendsto_of_available_strips hρ hrk hη hM
      (fun n=>hκ (ts n)) (fun n=>g (ts n)) (fun n=>hNorm (ts n))
      (fun n=>hReal (ts n)) (fun n=>hHigh (ts n)) (hGN.trans (hM.trans (by norm_num)))
      hGR hGH ((hCenter.tendsto t).comp hts) (fun n=>m1 (ts n)) (m1 t)
      (fun n=>hProfiles (ts n)) hGμ hL
    have hEq:radiusOperator hrk.le 1 G=radiusOperator (hrk.le.trans (hκ t)) 1 (g t):=by
      apply WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 1)
      simp only [G,physical_coefficients_radiusOperator]
    simpa only [hEq,Function.comp_def] using hh
  refine ⟨hPath,hCenter,?_⟩
  intro m
  have hh:=(coefficientCLM (weight ρ 1) m).continuous.comp hPath
  change Continuous (fun t=>coefficients (weight ρ 1)
    (radiusOperator (hrk.le.trans (hκ t)) 1 (g t)) m) at hh
  simpa only [physical_coefficients_radiusOperator] using hh

end EulerLean.Patch.TransportedWienerPathContinuity
