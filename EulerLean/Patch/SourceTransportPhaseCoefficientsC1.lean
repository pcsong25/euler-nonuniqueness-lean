import EulerLean.Patch.SourcePhaseCoefficientPaths
import EulerLean.Patch.TransportedCentroidContinuity
import EulerLean.Patch.SourceProbabilityMoments
import EulerLean.Patch.SourceNormalizationJetsC1
import EulerLean.Euler.IntervalFlowRestriction

/-! Literal phase columns on an actual transported source prefix.
Original inverse measure preservation and tag transport derive the current
moments and axes continuity. Each original horizon is retained; only the
common prefix is restricted. No phase path or coefficient jet is supplied. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceTransportPhaseCoefficientsC1
open Set Filter MeasureTheory Euler Vortex FullChartSmooth CanonicalSpatialRescaling
open CorrectedEnergyStatic SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem continuousOn_coefficients {T d τ tin S:ℝ} (hT:0≤T) (hd:0<d) (hτ:0<τ)
    (_htin:0≤tin) (_hS:0≤S) (hEnd:tin+τ*S≤T)
    {H:Fin 2→ℝ} (hTH:∀h,T≤H h)
    {Ω:Fin 2→ℝ→Plane→ℝ} {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h)
      (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h))
    (μ:Fin 2→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→Fin 4→Plane→ℝ)
    (htr:∀h i,Flow.ExactTransportOn (H h) (μ h i) (μ₀ h i) (X h))
    (h1:∀h i,MemLp (μ₀ h i) 1 volume) (hTop:∀h i,MemLp (μ₀ h i) ⊤ volume)
    (hmass:∀h i,(∫x:Plane,μ₀ h i x)=1)
    (R:Fin 2→ℝ) (hR:∀h,0≤R h)
    (hOwn:∀h,∀t∈Icc (0:ℝ) T,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (center (μ h i t)) (R h)→μ h i t x=0)
    (hBox:∀h,∀t∈Icc (0:ℝ) T,CenteredChart.axesCLM
      (fun i=>center (density d 1 (μ h i t)))∈SourceQuietChartClosure.sourceBox):
    (∀h,∀t∈Icc (0:ℝ) T,∀i,
      Integrable (fun x:Plane=>μ h i t x • x) volume ∧
      Integrable (fun y:Plane=>density d 1 (μ h i t) y • y) volume ∧
      center (density d 1 (μ h i t))=d⁻¹ • center (μ h i t)) ∧
    let γ:=fun h s=>CenteredChart.axesCLM
      (fun i=>center (density d 1 (μ h i (time tin τ s))))
    let a:=fun h s=>(Intrinsic.A (γ h s).1.1 (γ h s).1.2,
      ActualSaddle.U (γ h s).1.1 (γ h s).1.2,ActualSaddle.V (γ h s).1.1 (γ h s).1.2)
    ContinuousOn (fun s=>SourcePhaseRateDifference.coefficientA (a 1 s) (a 0 s)) (Icc (-(tin/τ)) S) ∧
    ContinuousOn (fun s=>SourcePhaseRateDifference.coefficientU (a 1 s) (a 0 s)) (Icc (-(tin/τ)) S) ∧
    ContinuousOn (fun s=>SourcePhaseRateDifference.coefficientV (a 1 s) (a 0 s)) (Icc (-(tin/τ)) S):=by
  have hflowT (h:Fin 2):Flow.IsInvertibleRegularLagrangianFlowOn T
      (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h):=(hflow h).restrict hT (hTH h)
  have htrT (h:Fin 2) (i:Fin 4):Flow.ExactTransportOn T (μ h i) (μ₀ h i) (X h):=
    (htr h i).restrict (hTH h)
  have hMom (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):=
    SourceProbabilityMoments.centroid hd
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflowT h) (htrT h i) (hTop h i) t ht).1
      (hOwn h t ht i)
  have hb (h:Fin 2) (i:Fin 4):ContinuousOn (fun t=>center (μ h i t)) (Icc (0:ℝ) T):=
    continuousOn_iff_continuous_domRestrict.mpr
      (TransportedCentroidContinuity.continuous_centroid (hR h) (hflowT h) (htrT h i)
        (h1 h i) (hTop h i) (hmass h i) (fun t ht=>hOwn h t ht i))
  have hy (h:Fin 2):ContinuousOn (fun t=>fun i=>center (density d 1 (μ h i t))) (Icc (0:ℝ) T):=
    continuousOn_pi.mpr (fun i=>((hb h i).const_smul d⁻¹).congr
      (fun t ht=>(hMom h t ht i).2.2))
  have hMap:MapsTo (time tin τ) (Icc (-(tin/τ)) S) (Icc (0:ℝ) T):=by
    intro s hs
    constructor
    · have hh:=mul_nonneg hτ.le (by linarith only [hs.1]:0≤s+tin/τ)
      have he:τ*(s+tin/τ)=time tin τ s:=by unfold time;field_simp [hτ.ne'];ring
      rwa [he] at hh
    · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd
  let γ:=fun h s=>CenteredChart.axesCLM
    (fun i=>center (density d 1 (μ h i (time tin τ s))))
  have hγ (h:Fin 2):ContinuousOn (γ h) (Icc (-(tin/τ)) S):=
    (CenteredChart.axesCLM.continuous.comp_continuousOn (hy h)).comp
      (by unfold time;fun_prop) hMap
  refine ⟨hMom,?_⟩
  exact SourcePhaseCoefficientPaths.continuousOn_coefficients (γ 1) (γ 0) (hγ 1) (hγ 0)
    (fun s hs=>hBox 1 _ (hMap hs)) (fun s hs=>hBox 0 _ (hMap hs))

end EulerLean.Patch.SourceTransportPhaseCoefficientsC1
