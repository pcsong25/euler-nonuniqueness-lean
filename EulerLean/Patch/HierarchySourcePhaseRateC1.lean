import EulerLean.Patch.HierarchySourceShapeRateC1
import EulerLean.Patch.SourceShapePathRegularity
import EulerLean.Vortex.SourcePhaseRateDifference

/-!
# Actual hierarchy source phase rate in a fixed local chart

Source (2.7), p.13 and (5.21), pp.53--54. ONE actual hierarchy shape-rate
producer retains its universal constant, original Euler/transport inputs,
weighted variance rows and SAME full chart jet. Its phase projection gives
a genuine derivative of the FIXED local mean-angle path and the scalar
error from the actual coordinate phase rate, with no constant enlargement.
This does not differentiate an arbitrary supplied phase representative or
construct a global phase lift or proportional two-history remainder.
-/

noncomputable section
namespace EulerLean.Patch.HierarchySourcePhaseRateC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex ConfigurationField
open scoped ENNReal Topology

/-- Genuine fixed local phase jet and its scalar residual, with the SAME shape-rate constant. -/
theorem exists_bound : ∃ C : ℝ, 0 < C ∧
    ∀ {T q L δ S : ℝ} (_hT : 0 < T) (_hq : 3 ≤ q) (_hL : Real.log 8 ≤ L)
    (_hScale : Real.log 2 ≤ 3*Scales.alpha q*L) (_hδ : 0 < δ) (_hδmax : δ ≤ 1/64)
    {n N : ℕ} (_hnN : n ≤ N) (_hS : 0 ≤ S) {tin : ℝ} (_htin : 0 ≤ tin)
    (_hEnd : tin+Scales.tau q L n*S ≤ T)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (_hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (_hΩ1 : MemLp Ω₀ 1 volume) (_hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (_htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (_hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (_h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (_hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (_hpos : ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ k j x)
    (_hmass : ∀ k ≤ N, ∀ j, (∫ x : Plane, μ₀ k j x)=1)
    (_hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (_hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))),
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
    let Vn := ClusterVarianceDynamics.exteriorField strength ν un
    let y := fun z j => centers ν j z
    ∀ s ∈ Ioo (0 : ℝ) S, ∀ Z : Plane,
      (∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j (time tin τ s) x=0) →
      (∀ j, centers (μ n) j (time tin τ s) ∈
        Metric.closedBall (Z+(Scales.R L n : Plane)) (δ*Scales.R L n)) →
      ∀ r ell : ℝ, 0 < r → 0 < ell → r ≤ ell/8 → 4*(d*r) < δ*Scales.R L n →
      (∀ j, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
      (∀ i j, j ≠ i → ell ≤ ‖centers ν i s-centers ν j s‖) →
      ∀ θ₀ : ℝ, ∀ p : FullChartSmooth.Parameters,
      p.1 ∈ smallSaddleBox → |p.2.1-θ₀| ≤ Real.pi/8 → ‖p.2.2‖ ≤ 1/16 →
      CenteredChart.axesCLM (y s)=FullChartSmooth.inverseTuple p →
      (∀ j, Integrable (fun x : Plane => ν j s x*‖x-centers ν j s‖^2) volume) ∧
      HasDerivAt y (fun j => centroidRate (ν j) un s) s ∧
      ∃ v : FullChartSmooth.Parameters,
        HasDerivAt (fun z => ForwardChart.forward θ₀ (CenteredChart.axesCLM (y z))) v s ∧
        ‖v-OffsetErrors.centralShapeVelocity (CenteredChart.axesCLM (y s))‖ ≤
          C*(‖p.2.2‖^2+τ*Scales.h L^Scales.beta q+
            (1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
              (∑ j, CorrectedEnergyStatic.variance (ν j s))) ∧
        HasDerivAt (fun z => ForwardChart.meanAngle θ₀
          (CenteredChart.axesCLM (y z)).1.1 (CenteredChart.axesCLM (y z)).1.2) v.2.1 s ∧
        |v.2.1-coordinatePhaseRate p.1| ≤
          C*(‖p.2.2‖^2+τ*Scales.h L^Scales.beta q+
            (1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
              (∑ j, CorrectedEnergyStatic.variance (ν j s))) := by
  obtain ⟨C,hC,hShape⟩ := HierarchySourceShapeRateC1.exists_bound
  refine ⟨C,hC,?_⟩
  intro T q L δ S hT hq hL hScale hδ hδmax n N hnN hS tin htin hEnd Ω Ω₀ X Y
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
  dsimp only
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
  let Vn := ClusterVarianceDynamics.exteriorField strength ν un
  let y := fun z j => centers ν j z
  intro s hs Z hcarrier hCenters r ell hr hell hrl hMargin hsupp hsep θ₀ p hp hθ hξ hchart
  obtain ⟨hVarI,hy,v,hv,hBound⟩ := hShape hT hq hL hScale hδ hδmax hnN hS htin hEnd
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    s hs Z hcarrier hCenters r ell hr hell hrl hMargin hsupp hsep θ₀ p hp hθ hξ hchart
  refine ⟨hVarI,hy,v,hv,hBound,?_,?_⟩
  · let phaseProjection : FullChartSmooth.Parameters →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ Plane).comp
        (ContinuousLinearMap.snd ℝ (ℝ×ℝ×ℝ) (ℝ×Plane))
    have hh := phaseProjection.hasFDerivAt.comp_hasDerivAt s hv
    simpa only [phaseProjection,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd',Function.comp_def,ForwardChart.forward] using! hh
  · have hPhys : CenteredChart.axesCLM (y s) ∈ LocalChart.physicalDomain θ₀ := by
      rw [hchart]
      exact LocalChart.inverseTuple_mem_physicalDomain θ₀ p
        (LocalChart.source_box_mem_parameterDomain θ₀ p hp hθ)
    have hCoord := SourceShapePathRegularity.coordinates_eq p hp hchart
    have hRate : (OffsetErrors.centralShapeVelocity (CenteredChart.axesCLM (y s))).2.1=
        coordinatePhaseRate p.1 := by
      change -Intrinsic.A _ _/Intrinsic.R _ _^2-
        2*Intrinsic.A _ _*Intrinsic.B _ _^2/(Intrinsic.R _ _^2*Intrinsic.Delta _ _)=_
      rw [actual_phase_eq_coordinatePhaseRate θ₀ _ hPhys,hCoord.1,hCoord.2.1,hCoord.2.2]
    have hProjection := (norm_fst_le (v-OffsetErrors.centralShapeVelocity
      (CenteredChart.axesCLM (y s))).2).trans
        (norm_snd_le (v-OffsetErrors.centralShapeVelocity (CenteredChart.axesCLM (y s))))
    have hh := hProjection.trans hBound
    simpa only [Prod.snd_sub,Prod.fst_sub,Real.norm_eq_abs,hRate] using hh

end EulerLean.Patch.HierarchySourcePhaseRateC1
