import EulerLean.Patch.SourceArcStopMonitorsC1
import EulerLean.Patch.TransportedCanonicalReference
import EulerLean.Patch.SourceProbabilityMoments
import EulerLean.Patch.SourceShapePathRegularity
import EulerLean.Vortex.ContinuousUnstableObservable

/-!
# Actual canonical quiet core, macro, variance and global chart monitors

Source pp.33--35,68--69. Original total/tag transport derives the
continuous canonical flow and genuine support maxima, variance and
centroid regularity BEFORE any quiet geometry or stop improvement.
The stable monitor reuses the true global unstable cutoff at (z,-w);
it agrees with literal V on the source box and stays continuous even
when an arbitrary uncontrolled state leaves that box. Physical time is
unchanged and d rescales only space. The chart trace requires its genuine
identity; bounds on the cutoffs do not select a chart or its positive-C branch.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalQuietStopMonitorsC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic Vortex
open scoped ENNReal Topology

def stableValue (p:Plane×Plane):ℝ:=ContinuousUnstableObservable.value (p.1,-p.2)

private theorem continuous_stableValue:Continuous stableValue:=
  ContinuousUnstableObservable.continuous_value.comp (continuous_fst.prodMk continuous_snd.neg)

private theorem stableValue_eq {p:Plane×Plane}
    (h:(1/4:ℝ)≤Intrinsic.A p.1 p.2*Intrinsic.R p.1 p.2):
    stableValue p=ActualSaddle.V p.1 p.2:=by
  have he:Intrinsic.A p.1 (-p.2)*Intrinsic.R p.1 (-p.2)=Intrinsic.A p.1 p.2*Intrinsic.R p.1 p.2:=by
    simp only [Intrinsic.A,Intrinsic.R,Complex.normSq_neg,norm_neg]
  rw [stableValue,ContinuousUnstableObservable.eq_actualU (by rwa [he])]
  unfold ActualSaddle.U ActualSaddle.V ActualSaddle.X ActualSaddle.Y Intrinsic.A Intrinsic.R Intrinsic.B
  simp only [Complex.normSq_neg,norm_neg,star_neg,mul_neg,Complex.neg_re,neg_neg,neg_div,sub_eq_add_neg]

theorem properties {T d:ℝ} (hT:0<T) (hd:0<d)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1:∀i,MemLp (μ₀ i) 1 volume) (hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (hpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ i x)
    (hmass:∀i,(∫x:Plane,μ₀ i x)=1) (hc:∀i,HasCompactSupport (μ₀ i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane))) (b0:Plane):
    let u:=fun t=>canonicalVelocity (Ω t)
    let F:=IntervalContinuousFlow.forward T u
    let G:=IntervalContinuousFlow.inverse T u
    let Z:=TransportedCanonicalReference.reference T Ω
    let σ:=SourceSupportRadiusContinuity.rawRadius μ₀ F (centers μ)
    let ρ:=SourceSupportRadiusContinuity.rawRadius μ₀ F (fun _ t=>Z t+b0)
    let y:=fun t j=>center (CanonicalSpatialRescaling.density d 1 (μ j t))
    let axes:=fun t=>CenteredChart.axesCLM (y t)
    Flow.IsInvertibleRegularLagrangianFlowOn T u F G ∧
    (∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) F) ∧
    ContinuousOn σ (Icc (0:ℝ) T) ∧ ContinuousOn ρ (Icc (0:ℝ) T) ∧
    (∀t∈Icc (0:ℝ) T,∀R≥0,σ t≤R ↔
      ∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers μ i t) R→μ i t x=0) ∧
    (∀t∈Icc (0:ℝ) T,∀R≥0,ρ t≤R ↔
      ∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z t+b0) R→μ i t x=0) ∧
    (∀i,AbsolutelyContinuousOnInterval (centers μ i) 0 T) ∧
    ContinuousOn (fun t=>∑i,variance (μ i t)) (Icc (0:ℝ) T) ∧
    (∀t∈Icc (0:ℝ) T,∀j,
      Integrable (fun x:Plane=>μ j t x • x) volume ∧
      Integrable (fun x:Plane=>CanonicalSpatialRescaling.density d 1 (μ j t) x • x) volume ∧
      y t j=d⁻¹ • centers μ j t) ∧
    ContinuousOn y (Icc (0:ℝ) T) ∧
    ContinuousOn (fun t=>Intrinsic.A (axes t).1.1 (axes t).1.2) (Icc (0:ℝ) T) ∧
    ContinuousOn (fun t=>stableValue (axes t).1) (Icc (0:ℝ) T) ∧
    ContinuousOn (fun t=>(axes t).2) (Icc (0:ℝ) T) ∧
    ∀t∈Icc (0:ℝ) T,∀A U V θ:ℝ,∀ξ:Plane,
      |A-1|≤1/16→|U|≤1/16→|V|≤1/16→
      axes t=FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ))→
      Intrinsic.A (axes t).1.1 (axes t).1.2=A ∧ stableValue (axes t).1=V ∧ (axes t).2=ξ:=by
  dsimp only
  let u:=fun t=>canonicalVelocity (Ω t)
  let F:=IntervalContinuousFlow.forward T u
  let G:=IntervalContinuousFlow.inverse T u
  let Z:=TransportedCanonicalReference.reference T Ω
  let y:=fun t j=>center (CanonicalSpatialRescaling.density d 1 (μ j t))
  let axes:=fun t=>CenteredChart.axesCLM (y t)
  obtain ⟨hu,U,hU,Ao,hAo,Co,hCo,hRange,hspeed,hmod⟩:=
    TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) hT.le (fun _=>(1:ℝ))
      (μ:=fun _=>Ω) (μ₀:=fun _=>Ω₀) hflow (fun _=>hΩtr) (fun _=>hΩ1) (fun _=>hΩTop)
  have he:ClusterVarianceDynamics.clusterVorticity (fun _:Unit=>(1:ℝ)) (fun _:Unit=>Ω)=Ω:=by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [he] at hu hspeed hmod
  obtain ⟨hFlowF,hTrF,hFC,hCoreC,hCoreIff,hb,hVarC,_,_⟩:=SourceArcStopMonitorsC1.properties
    hT hU hAo hCo hRange.le hflow hu hspeed hmod μ μ₀ htr h1 hTop hpos hmass hμ
    (fun i=>tsupport (μ₀ i)) hc
    (fun i=>Eventually.of_forall fun x hx=>image_eq_zero_of_notMem_tsupport hx) (∅:Set (Fin 4→Plane))
  have hRep:(fun i=>SourceInitialRearrangement.compactRepresentative (tsupport (μ₀ i)) (μ₀ i))=μ₀:=by
    funext i x
    by_cases hx:x∈tsupport (μ₀ i)
    · exact Set.indicator_of_mem hx _
    · simp only [SourceInitialRearrangement.compactRepresentative,Set.indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport hx]
  rw [hRep] at hCoreC hCoreIff
  have hRef:=TransportedCanonicalReference.bounds (q:=(3:ℝ))
    (M:=(eLpNorm Ω₀ 1 volume).toReal+(eLpNorm Ω₀ (ENNReal.ofReal 3) volume).toReal)
    hT (by norm_num) hflow hΩtr hΩ1 hΩTop le_rfl
  have hMacro:=SourceSupportRadiusContinuity.source_properties hT.le hFlowF hTrF h1 hpos hmass hc hFC
    (fun _ t=>Z t+b0) (fun _=>hRef.2.2.1.add
      ((contDiff_const:ContDiff ℝ 1 (fun _:ℝ=>b0)).contDiffOn.absolutelyContinuousOnInterval))
  have hMom (t:ℝ) (ht:t∈Icc (0:ℝ) T) (j:Fin 4):
      Integrable (fun x:Plane=>μ j t x • x) volume ∧
      Integrable (fun x:Plane=>CanonicalSpatialRescaling.density d 1 (μ j t) x • x) volume ∧
      y t j=d⁻¹ • centers μ j t:=by
    have hCT:MemLp (μ j t) ⊤ volume:=
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j) (hTop j) t ht).1
    have hCarrier:= (hCoreIff t ht _ (SourceSupportRadiusContinuity.rawRadius_nonneg μ₀ F (centers μ) t)).mp le_rfl j
    exact SourceProbabilityMoments.centroid hd hCT hCarrier
  have hy:ContinuousOn y (Icc (0:ℝ) T):=continuousOn_pi.mpr (fun j=>
    (((hb j).continuousOn.mono Icc_subset_uIcc).const_smul d⁻¹).congr
      (fun t ht=>(hMom t ht j).2.2))
  have hAxes:=CenteredChart.axesCLM.continuous.comp_continuousOn hy
  have hAC:ContinuousOn (fun t=>Intrinsic.A (axes t).1.1 (axes t).1.2) (Icc (0:ℝ) T):=by
    unfold Intrinsic.A
    exact (Complex.continuous_normSq.comp_continuousOn hAxes.fst.fst).sub
      (Complex.continuous_normSq.comp_continuousOn hAxes.fst.snd)
  refine ⟨hFlowF,hTrF,hCoreC,hMacro.1,hCoreIff,hMacro.2.2.2,hb,hVarC,hMom,hy,hAC,
    continuous_stableValue.comp_continuousOn hAxes.fst,hAxes.snd,?_⟩
  intro t ht A U V θ ξ hA hU hV hChart
  change axes t=FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ)) at hChart
  have hBox:(A,U,V)∈smallSaddleBox:=by
    refine ⟨?_,?_,?_⟩ <;> constructor <;>
      linarith [(abs_le.mp hA).1,(abs_le.mp hA).2,(abs_le.mp hU).1,(abs_le.mp hU).2,
        (abs_le.mp hV).1,(abs_le.mp hV).2]
  have hCoord:=SourceShapePathRegularity.coordinates_eq ((A,U,V),(θ,ξ)) hBox hChart
  have hMargin:(1/4:ℝ)≤Intrinsic.A (axes t).1.1 (axes t).1.2*Intrinsic.R (axes t).1.1 (axes t).1.2:=by
    rw [hChart]
    exact (by norm_num : (1/4:ℝ)≤105/128).trans (ContinuousUnstableObservable.source_box_margin A U V θ hA hU hV)
  exact ⟨hCoord.1,(stableValue_eq hMargin).trans hCoord.2.2,congrArg Prod.snd hChart⟩

end EulerLean.Patch.CanonicalQuietStopMonitorsC1
