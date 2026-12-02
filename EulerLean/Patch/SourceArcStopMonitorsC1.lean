import EulerLean.Patch.SourceSupportRadiusContinuity
import EulerLean.Patch.SourceInitialRearrangement
import EulerLean.Patch.IntervalSignedVarianceTransport
import EulerLean.Euler.IntervalContinuousFlow
import EulerLean.Vortex.SourceRigidResidual
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Genuine simultaneous arc-stop monitors from the original transport

Source pp.35--36 and80: the support radius, total variance and distance
to one fixed arc set must be continuous on the SAME actual interval.
An essential initial carrier supplies an explicit compact representative.
The original Osgood drift constructs a continuous flow representative;
proved uniqueness transfers the actual density transport. The actual
support maximum has its exact essential-carrier characterization.
Genuine transported centroid/variance AC and primary distance continuity
then give the other monitors before any quantitative improvement.
No monitor continuity, first contact, confinement, variance bound, phase
choice, derivative law or crossing is supplied as an input.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceArcStopMonitorsC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open scoped ENNReal Topology

theorem properties {T U Ao Co : ℝ} (hT : 0<T) (hU : 0≤U) (hAo : 0<Ao) (hCo : 0≤Co)
    {u X Y : ℝ→Plane→Plane} (hRange : 1+2*U*T≤Ao)
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (hu : ContinuousOn (Function.uncurry u) (Icc (0:ℝ) T ×ˢ univ))
    (hspeed : ∀ t∈Icc (0:ℝ) T,∀ x:Plane,‖u t x‖≤U)
    (hmod : ∀ t∈Icc (0:ℝ) T,∀ x y:Plane,‖x-y‖≤Ao →
      ‖u t x-u t y‖≤Co*Osgood.osgoodModulus Ao ‖x-y‖)
    (μ : Fin 4→ℝ→Plane→ℝ) (μ₀ : Fin 4→Plane→ℝ)
    (htr : ∀ i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i,MemLp (μ₀ i) 1 volume) (hTop : ∀ i,MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i,∀ᵐ x ∂(volume:Measure Plane),0≤μ₀ i x)
    (hmass : ∀ i,(∫ x:Plane,μ₀ i x)=1)
    (hμ : ∀ i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (K : Fin 4→Set Plane) (hK : ∀ i,IsCompact (K i))
    (hCarrier : ∀ i,∀ᵐ x ∂(volume:Measure Plane),x∉K i → μ₀ i x=0)
    (E : Set (Fin 4→Plane)) :
    let μc:=fun i=>SourceInitialRearrangement.compactRepresentative (K i) (μ₀ i)
    let F:=IntervalContinuousFlow.forward T u
    let G:=IntervalContinuousFlow.inverse T u
    let σ:=SourceSupportRadiusContinuity.rawRadius μc F (centers μ)
    let Yc:=fun t i=>centers μ i t-Vortex.SourceRigidResidual.mean (fun j=>centers μ j t)
    Flow.IsInvertibleRegularLagrangianFlowOn T u F G ∧
    (∀ i,Flow.ExactTransportOn T (μ i) (μ₀ i) F) ∧
    ContinuousOn (Function.uncurry F) (Icc (0:ℝ) T ×ˢ univ) ∧
    ContinuousOn σ (Icc (0:ℝ) T) ∧
    (∀ t∈Icc (0:ℝ) T,∀ R≥0,σ t≤R ↔
      ∀ i,∀ᵐ x ∂(volume:Measure Plane),x∉Metric.closedBall (centers μ i t) R → μ i t x=0) ∧
    (∀ i,AbsolutelyContinuousOnInterval (centers μ i) 0 T) ∧
    ContinuousOn (fun t=>∑ i,CorrectedEnergyStatic.variance (μ i t)) (Icc (0:ℝ) T) ∧
    ContinuousOn Yc (Icc (0:ℝ) T) ∧
    ContinuousOn (fun t=>Metric.infDist (Yc t) E) (Icc (0:ℝ) T) := by
  dsimp only
  let μc:=fun i=>SourceInitialRearrangement.compactRepresentative (K i) (μ₀ i)
  let F:=IntervalContinuousFlow.forward T u
  let G:=IntervalContinuousFlow.inverse T u
  have he (i:Fin 4) : μc i=ᵐ[volume] μ₀ i:=SourceInitialRearrangement.compactRepresentative_ae_eq (hCarrier i)
  have hc1 (i:Fin 4) : MemLp (μc i) 1 volume:=(memLp_congr_ae (he i)).mpr (h1 i)
  have hcTop (i:Fin 4) : MemLp (μc i) ⊤ volume:=(memLp_congr_ae (he i)).mpr (hTop i)
  have hcCS (i:Fin 4) : HasCompactSupport (μc i):=
    SourceInitialRearrangement.hasCompactSupport_compactRepresentative (hK i) (μ₀ i)
  have hcPos (i:Fin 4) : ∀ᵐ x ∂(volume:Measure Plane),0≤μc i x:=by
    filter_upwards [he i,hpos i] with x hx hp
    rwa [hx]
  have hcMass (i:Fin 4) : (∫ x:Plane,μc i x)=1:=(integral_congr_ae (he i)).trans (hmass i)
  have hTrC (i:Fin 4) : Flow.ExactTransportOn T (μ i) (μc i) X:=
    (SourceInitialRearrangement.exactTransportOn_congr_initial (he i)).mpr (htr i)
  have hFG:=IntervalContinuousFlow.continuous_forward_inverse hT hU hAo hCo hRange hu hspeed hmod
  have hFlowF : Flow.IsInvertibleRegularLagrangianFlowOn T u F G:=
    IntervalContinuousFlow.regularLagrangianFlow hT hU hAo hCo hRange hu hspeed hmod hflow
  have hTrF (i:Fin 4) : Flow.ExactTransportOn T (μ i) (μ₀ i) F:=
    IntervalContinuousFlow.exactTransport_forward hT hU hAo hCo hRange hu hspeed hmod hflow (htr i)
  have hTrCF (i:Fin 4) : Flow.ExactTransportOn T (μ i) (μc i) F:=
    IntervalContinuousFlow.exactTransport_forward hT hU hAo hCo hRange hu hspeed hmod hflow (hTrC i)
  have hFC : ContinuousOn (Function.uncurry F) (Icc (0:ℝ) T ×ˢ univ):=by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hFG.1.comp (show Continuous (fun p:Icc (0:ℝ) T ×ˢ (univ:Set Plane)=>
      ((⟨p.1.1,p.2.1⟩:Icc (0:ℝ) T),p.1.2)) by fun_prop)
  have huAE : AEStronglyMeasurable (Function.uncurry u)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=by
    simpa only [←Measure.prod_restrict,Measure.restrict_univ] using
      hu.aestronglyMeasurable (μ:=(volume:Measure ℝ).prod (volume:Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  have hb (i:Fin 4) : AbsolutelyContinuousOnInterval (centers μ i) 0 T:=
    (IntervalCentroidTransport.centroid_transport hT hflow (hTrC i)
      (memLp_one_iff_integrable.mp (hc1 i)) (hcCS i) (hμ i) huAE hU hspeed).2.1
  have hSupport:=SourceSupportRadiusContinuity.source_properties hT.le hFlowF hTrCF hc1 hcPos hcMass hcCS hFC (centers μ) hb
  have hVariance:=IntervalSignedVarianceTransport.signed_variance_transport hT
    (fun _:Fin 4=>(1:ℝ)) μ μc hflow hTrC hc1 hcTop hcMass hcCS hμ huAE hU hspeed
  have hbC (i:Fin 4) : ContinuousOn (centers μ i) (Icc (0:ℝ) T):=(hb i).continuousOn.mono Icc_subset_uIcc
  have hMean : ContinuousOn (fun t=>Vortex.SourceRigidResidual.mean (fun i=>centers μ i t)) (Icc (0:ℝ) T):=by
    unfold Vortex.SourceRigidResidual.mean Vortex.centroid
    exact (((hbC 0).add (hbC 1)).add (hbC 2)).add (hbC 3) |>.div_const 4
  have hCentered : ContinuousOn (fun t i=>centers μ i t-Vortex.SourceRigidResidual.mean (fun j=>centers μ j t)) (Icc (0:ℝ) T):=
    continuousOn_pi.mpr (fun i=>(hbC i).sub hMean)
  exact ⟨hFlowF,hTrF,hFC,hSupport.1,hSupport.2.2.2,hb,hVariance.2.2.2.2.2,hCentered,
    (Metric.continuous_infDist_pt E).comp_continuousOn hCentered⟩

end EulerLean.Patch.SourceArcStopMonitorsC1
