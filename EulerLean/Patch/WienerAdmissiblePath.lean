import EulerLean.Patch.WienerAdmissiblePrefix
import EulerLean.Patch.TransportedWienerPathContinuity

/-!
# An actual continuous path from pointwise material admissibility

Source PDF26/86--87. Any actual available-strip profile is chosen at each
time from the proved pointwise predicate. Actual RLF transport and the
whole-sequence endpoint theorem supply continuity after true downward
restriction, without assuming continuity of this choice. The original
tag and raw centroid are retained. Intrinsic modes identify the result
independently of every such profile choice.

A fixed strict radius gap gives genuine order2 summability and its
linear norm bound at EVERY closed time. Actual radial carriers and
first-moment integrability are derived from the same physical profiles.
No contour path, time jet, energy inequality or local existence oracle
is input. Global C1/ODE transfer is a separate subsequent obligation.
-/

noncomputable section
namespace EulerLean.Patch.WienerAdmissiblePath
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerSlowPhysicalEvolution WienerRadiusRestriction
open scoped Topology
local notation "E"=>Space ℤ

theorem exists_path {H η ε κstar Λ M Q₀ L ρ κmin:ℝ}
    (hη:0<η) (hρ:0<ρ) (hrk:ρ<κmin) (hM:M≤1/1024)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn H μ μ₀ X)
    (h1:MemLp μ₀ 1 volume) (hTop:MemLp μ₀ ⊤ volume) (hmass:(∫x:Plane,μ₀ x)=1)
    {V:ℝ→Plane→Plane} (hRange:∀t∈Icc (0:ℝ) H,κmin≤κstar-Λ*t)
    (hAd:∀t∈Icc (0:ℝ) H,WienerAdmissiblePrefix.AdmissibleAt η ε κstar Λ M Q₀ L V μ t):
    ∃g:Icc (0:ℝ) H→E,Continuous g ∧
      Continuous (fun t:Icc (0:ℝ) H=>MaterialDiskForcingTime.firstMoment μ t) ∧
      (∀m:ℤ,Continuous (fun t:Icc (0:ℝ) H=>WienerIntrinsicProfile.modes η (μ t) m)) ∧
      ∀t:Icc (0:ℝ) H,WienerReality.reality (g t)=g t ∧ WienerProjections.low (g t)=0 ∧ ‖g t‖≤M ∧
        μ t=ᵐ[volume] initialDensity hρ.le η (MaterialDiskForcingTime.firstMoment μ t) (g t) ∧
        coefficients (weight ρ 1) (g t)=WienerIntrinsicProfile.modes η (μ t) ∧
        Integrable (fun x:Plane=>μ t x • x) volume ∧
        (∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) (2*η)→μ t x=0) ∧
        Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (g t) m‖) ∧
        wienerNorm ρ 2 (coefficients (weight ρ 1) (g t))≤WienerDerivativeGain.gainConstant ρ κmin*M:=by
  classical
  let I:=Icc (0:ℝ) H
  have hAll (t:I):WienerAdmissiblePrefix.AdmissibleAt η ε κstar Λ M Q₀ L V μ t:=hAd t t.property
  choose hσ G hNorm hReal hHigh hProfiles _ using hAll
  let σ:I→ℝ:=fun t=>κstar-Λ*t
  have hκ (t:I):κmin≤σ t:=hRange t t.property
  have hPath:=TransportedWienerPathContinuity.continuous_path hρ hrk hη hM hflow htransport
    h1 hTop hmass hκ G hNorm hReal hHigh hProfiles
  let g:I→E:=fun t=>radiusOperator (hrk.le.trans (hκ t)) 1 (G t)
  have hNormg (t:I):‖g t‖≤M:=
    (WienerChartRadiusCompatibility.norm_radius_le (hrk.le.trans (hκ t)) _).trans (hNorm t)
  have hRealg (t:I):WienerReality.reality (g t)=g t:=
    WienerChartRadiusCompatibility.preserves_reality (hrk.le.trans (hκ t)) _ (hReal t)
  have hHighg (t:I):WienerProjections.low (g t)=0:=
    WienerChartRadiusCompatibility.preserves_high (hrk.le.trans (hκ t)) _ (hHigh t)
  have hProfile (t:I):μ t=ᵐ[volume] initialDensity hρ.le η (MaterialDiskForcingTime.firstMoment μ t) (g t):=by
    have hh:=initialDensity_radius hρ.le (hρ.le.trans (hrk.le.trans (hκ t)))
      (hrk.le.trans (hκ t)) η (MaterialDiskForcingTime.firstMoment μ t) (G t)
      ((hNorm t).trans (hM.trans (by norm_num)))
    exact (hProfiles t).trans (Eventually.of_forall (fun x=>congrFun hh.symm x))
  have hRep (t:I):WienerIntrinsicProfile.Represents η (μ t) ρ
      (MaterialDiskForcingTime.firstMoment μ t) (g t):=
    ⟨hρ.le,(hNormg t).trans (hM.trans (by norm_num)),hHighg t,hRealg t,hProfile t⟩
  have hModes (t:I):coefficients (weight ρ 1) (g t)=WienerIntrinsicProfile.modes η (μ t):=
    (WienerIntrinsicProfile.modes_eq hη (hRep t)).symm
  refine ⟨g,hPath.1,hPath.2.1,?_,?_⟩
  · intro m
    have hh:=(coefficientCLM (weight ρ 1) m).continuous.comp hPath.1
    exact hh.congr (fun t=>congrFun (hModes t) m)
  · intro t
    have hProp:=initialDensity_properties hρ.le hη (MaterialDiskForcingTime.firstMoment μ t)
      (g t) ((hNormg t).trans (hM.trans (by norm_num)))
    have hCarrier:∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) (2*η)→μ t x=0:=by
      filter_upwards [hProfile t] with x hx
      exact fun hout=>hx.trans (hProp.2.2.2 x hout)
    let F:E:=radiusOperator (hκ t) 1 (G t)
    have hFN:‖F‖≤M:=(WienerChartRadiusCompatibility.norm_radius_le (hκ t) _).trans (hNorm t)
    have hGain:=WienerDerivativeGain.output_weighted_summability hrk 1 F
    have hCoeff:coefficients (weight κmin 1) F=coefficients (weight ρ 1) (g t):=by
      simp only [F,g,physical_coefficients_radiusOperator]
    rw [hCoeff] at hGain
    exact ⟨hRealg t,hHighg t,hNormg t,hProfile t,hModes t,
      (WienerIntrinsicProfile.firstMoment_eq hη (hRep t)).1,hCarrier,hGain.1,
      hGain.2.trans (mul_le_mul_of_nonneg_left hFN (WienerDerivativeGain.gainConstant_pos hrk).le)⟩

end EulerLean.Patch.WienerAdmissiblePath
