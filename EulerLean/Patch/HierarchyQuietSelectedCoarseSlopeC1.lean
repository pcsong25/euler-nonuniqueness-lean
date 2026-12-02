import EulerLean.Patch.HierarchyQuietSelectedCoarseComparisonC1
import Mathlib.Analysis.Calculus.Deriv.Slope
import EulerLean.Patch.HierarchyNthSourceAbsoluteGradientC1
import EulerLean.Vortex.SourceShapeProjection
import EulerLean.Vortex.SourcePhaseProjection
import EulerLean.Vortex.SourceConfigurationDifference
import EulerLean.Vortex.SourceOffsetProjection
import EulerLean.Patch.HierarchySourceMeanBallGapC1
import EulerLean.Patch.HierarchyNthSourceMeanVelocityC1
import EulerLean.Patch.HierarchyAlignedCenterRebase
import EulerLean.Patch.HierarchyNormalizedRemoteSplit
import EulerLean.Patch.SpatialDensityMoments
import EulerLean.Vortex.SourceRigidResidual
import EulerLean.Patch.HierarchyQuietSelectedLowerCoordinateC1
import EulerLean.Patch.HierarchyUpperTailCentroidAverage
import EulerLean.Patch.NeutralClusterVelocityTaylor

/-!
# Actual selected coarse parameter slopes

Source PDF pp.47–54: retain one selected family and its actual phase/graph witnesses.
The observed-clock derivative and right norm slope keep the fine configuration,
variance and current own-cutoff impulse/cost tails explicit. The patch-gradient
payment uses the literal radius one eighth and retains its donor-scale eta power.
-/
set_option autoImplicit false
noncomputable section

namespace EulerLean.Patch.SelectedObservedCoarseSlopeHelper
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open CanonicalSpatialRescaling CorrectedEnergyStatic Vortex ConfigurationField FullChartSmooth
open HierarchyNormalizedRemoteSplit HierarchyCommonObserverRemoteSplit
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedCoarseComparisonC1
open scoped ENNReal Topology

def ObservedSlopeData (q L t tinObs sObs Ccentral CqShape CqPhase Clinear:ℝ) (j n N:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (Φ:Fin 2→ℝ→ℝ):Prop:=
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let u:=t/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h j)
  let un:=fun h=>velocity 0 τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h s i=>centers (ν h) i s
  let γ:=fun h s=>CenteredChart.axesCLM (y h s)
  let Θ:=fun h s=>Φ h (time 0 τ s)
  let p:Fin 2→Parameters:=fun h=>
    ((Intrinsic.A (γ h u).1.1 (γ h u).1.2,ActualSaddle.U (γ h u).1.1 (γ h u).1.2,
      ActualSaddle.V (γ h u).1.1 (γ h u).1.2),(Θ h u,(γ h u).2))
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let yc:=fun h i=>y h u i-m h
  let Hc:=fun h=>centered 0 τ d (commonLower q L n j strength (μ h)) u (m h)
  let Hn:=fun h=>if j<n then centered 0 τ d
    (fun t x=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ h k i t) n x) u (m h) else 0
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) u (m h)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let Q:Fin 2→SourceShapeProjection.Shape:=fun h=>
    (0,coordinateRate (p h).1*(p h).1.2.1,-coordinateRate (p h).1*(p h).1.2.2)+
      SourceQuadraticShapeDifference.coordinateError (p h)+
      SourceShapeProjection.projected (p h) (Hc h)+SourceShapeProjection.projected (p h) (Hn h)+
      SourceShapeProjection.projected (p h) (Hu h)+HierarchySourceShapeResidualC1.patch (p h) (e h)
  let Xr:=fun h=>SourceOffsetProjection.projected (yc h) (Hc h)+
    SourceOffsetProjection.projected (yc h) (Hn h)+SourceOffsetProjection.projected (yc h) (Hu h)+
    SourceOffsetProjection.Loff (e h)
  let phaseResidual:=(SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0))+
    (SourcePhaseProjection.projected (p 1) (Hc 1)-SourcePhaseProjection.projected (p 0) (Hc 0))+
    (SourcePhaseProjection.projected (p 1) (Hn 1)-SourcePhaseProjection.projected (p 0) (Hn 0))+
    (SourcePhaseProjection.projected (p 1) (Hu 1)-SourcePhaseProjection.projected (p 0) (Hu 0))+
    (HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0))
  let phaseColumns:=SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1*((p 1).1.1-(p 0).1.1)+
    SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1*((p 1).1.2.1-(p 0).1.2.1)+
    SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1*((p 1).1.2.2-(p 0).1.2.2)
  let phaseRate:=phaseColumns+phaseResidual
  let rho:=Scales.tau q L n/τ
  let fullRhs:Parameters:=(Q 1-Q 0,(phaseRate,Xr 1-Xr 0))
  let path:=fun h z=>actualParameters q L (μ h) j (Φ h) (time tinObs (Scales.tau q L n) z)
  let group:=fun H:Fin 2→Plane→Plane=>
    ‖SourceShapeProjection.projected (p 1) (H 1)-SourceShapeProjection.projected (p 0) (H 0)‖+
    |SourcePhaseProjection.projected (p 1) (H 1)-SourcePhaseProjection.projected (p 0) (H 0)|+
    ‖SourceOffsetProjection.projected (yc 1) (H 1)-SourceOffsetProjection.projected (yc 0) (H 0)‖
  let K:=Ccentral+3*Clinear+(33/256)*(CqShape+CqPhase)
  let actualDelta:=actualParameters q L (μ 1) j (Φ 1) t-actualParameters q L (μ 0) j (Φ 0) t
  let B:=K*‖actualDelta‖+group Hc+group Hn+group Hu+
    ‖HierarchySourceShapeResidualC1.patch (p 1) (e 1)-HierarchySourceShapeResidualC1.patch (p 0) (e 0)‖+
    |HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0)|+
    ‖SourceOffsetProjection.Loff (e 1-e 0)‖
  (path 1 sObs-path 0 sObs)=actualDelta ∧
  (∀h,yc h=inverseConfiguration (p h)) ∧ ‖fullRhs‖≤B ∧
  HasDerivAt (fun z=>path 1 z-path 0 z) (rho • fullRhs) sObs ∧
  ‖deriv (fun z=>path 1 z-path 0 z) sObs‖≤rho*B ∧
  ∀ε>0,∀ᶠ h:ℝ in 𝓝[>] 0,
    (‖path 1 (sObs+h)-path 0 (sObs+h)‖-‖path 1 sObs-path 0 sObs‖)/h<rho*B+ε

private theorem observed_coarse_slope_at
    {q L δ T t tinObs sObs Cphase Cres Cquad Clinear Cscaled Cevt rQuiet CpatchQ Ccentral CqShape CqPhase:ℝ}
    (hStatic:CoarseFullRhsNormCapability Ccentral CqShape CqPhase)
    {n N:ℕ} (j:Fin n) (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (ht:t∈Ioo (0:ℝ) T) (hObs:time tinObs (Scales.tau q L n) sObs=t)
    (Φ:Fin 2→ℝ→ℝ)
    (hGiven:GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j)
      Cphase Cres Cquad Clinear Cscaled Cevt rQuiet CpatchQ j N Ω μ Φ)
    (hPhase:ObservedPhaseData q L T t tinObs sObs Clinear Cquad Cres j n N Ω μ Φ)
    (hFull:ObservedFullData q L t tinObs sObs j n N Ω μ Φ)
    (hParam:∀h,(actualParameters q L (μ h) j (Φ h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) j (Φ h) t).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
        inverseTuple (actualParameters q L (μ h) j (Φ h) t)):
    (∀h i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ h j i t) x • x) volume ∧
      center (density (Scales.d q L j) 1 (μ h j i t))=(Scales.d q L j)⁻¹ • center (μ h j i t)) ∧
    GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j)
      Cphase Cres Cquad Clinear Cscaled Cevt rQuiet CpatchQ j N Ω μ Φ ∧
    ObservedPhaseData q L T t tinObs sObs Clinear Cquad Cres j n N Ω μ Φ ∧
    ObservedFullData q L t tinObs sObs j n N Ω μ Φ ∧
    ObservedSlopeData q L t tinObs sObs Ccentral CqShape CqPhase Clinear j n N Ω μ Φ:=by
  have hτ:0<Scales.tau q L j:=Scales.tau_pos q L j
  have hEnd:0+Scales.tau q L j*(T/Scales.tau q L j)=T:=by
    rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have hFirst (h:Fin 2) (i:Fin 4):Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ h j i t) x • x) volume ∧
      center (density (Scales.d q L j) 1 (μ h j i t))=(Scales.d q L j)⁻¹ • center (μ h j i t):=by
    exact (hGiven.1 h).1 t (by rw [hEnd];exact Ioo_subset_Icc_self ht) i
  refine ⟨hFirst,hGiven,hPhase,hFull,?_⟩
  dsimp only [ObservedSlopeData]
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let u:=t/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h j)
  let un:=fun h=>velocity 0 τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h s i=>centers (ν h) i s
  let γ:=fun h s=>CenteredChart.axesCLM (y h s)
  let Θ:=fun h s=>Φ h (time 0 τ s)
  let p:Fin 2→Parameters:=fun h=>
    ((Intrinsic.A (γ h u).1.1 (γ h u).1.2,ActualSaddle.U (γ h u).1.1 (γ h u).1.2,
      ActualSaddle.V (γ h u).1.1 (γ h u).1.2),(Θ h u,(γ h u).2))
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let yc:=fun h i=>y h u i-m h
  let Hc:=fun h=>centered 0 τ d (commonLower q L n j strength (μ h)) u (m h)
  let Hn:=fun h=>if j<n then centered 0 τ d
    (fun t x=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ h k i t) n x) u (m h) else 0
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) u (m h)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let Q:Fin 2→SourceShapeProjection.Shape:=fun h=>
    (0,coordinateRate (p h).1*(p h).1.2.1,-coordinateRate (p h).1*(p h).1.2.2)+
      SourceQuadraticShapeDifference.coordinateError (p h)+
      SourceShapeProjection.projected (p h) (Hc h)+SourceShapeProjection.projected (p h) (Hn h)+
      SourceShapeProjection.projected (p h) (Hu h)+HierarchySourceShapeResidualC1.patch (p h) (e h)
  let Xr:=fun h=>SourceOffsetProjection.projected (yc h) (Hc h)+
    SourceOffsetProjection.projected (yc h) (Hn h)+SourceOffsetProjection.projected (yc h) (Hu h)+
    SourceOffsetProjection.Loff (e h)
  let phaseResidual:=(SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0))+
    (SourcePhaseProjection.projected (p 1) (Hc 1)-SourcePhaseProjection.projected (p 0) (Hc 0))+
    (SourcePhaseProjection.projected (p 1) (Hn 1)-SourcePhaseProjection.projected (p 0) (Hn 0))+
    (SourcePhaseProjection.projected (p 1) (Hu 1)-SourcePhaseProjection.projected (p 0) (Hu 0))+
    (HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0))
  let phaseColumns:=SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1*((p 1).1.1-(p 0).1.1)+
    SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1*((p 1).1.2.1-(p 0).1.2.1)+
    SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1*((p 1).1.2.2-(p 0).1.2.2)
  let phaseRate:=phaseColumns+phaseResidual
  let rho:=Scales.tau q L n/τ
  let fullRhs:Parameters:=(Q 1-Q 0,(phaseRate,Xr 1-Xr 0))
  let path:=fun h z=>actualParameters q L (μ h) j (Φ h) (time tinObs (Scales.tau q L n) z)
  let group:=fun H:Fin 2→Plane→Plane=>
    ‖SourceShapeProjection.projected (p 1) (H 1)-SourceShapeProjection.projected (p 0) (H 0)‖+
    |SourcePhaseProjection.projected (p 1) (H 1)-SourcePhaseProjection.projected (p 0) (H 0)|+
    ‖SourceOffsetProjection.projected (yc 1) (H 1)-SourceOffsetProjection.projected (yc 0) (H 0)‖
  let K:=Ccentral+3*Clinear+(33/256)*(CqShape+CqPhase)
  let actualDelta:=actualParameters q L (μ 1) j (Φ 1) t-actualParameters q L (μ 0) j (Φ 0) t
  let B:=K*‖actualDelta‖+group Hc+group Hn+group Hu+
    ‖HierarchySourceShapeResidualC1.patch (p 1) (e 1)-HierarchySourceShapeResidualC1.patch (p 0) (e 0)‖+
    |HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0)|+
    ‖SourceOffsetProjection.Loff (e 1-e 0)‖
  have hTime:time 0 τ u=t:=by rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hId (h:Fin 2):p h=actualParameters q L (μ h) j (Φ h) t:=hPhase.1 h
  have hSmall (h:Fin 2):(p h).1∈smallSaddleBox ∧ ‖(p h).2.2‖≤1/16:=by
    rw [hId h]
    exact ⟨(hParam h).1,(hParam h).2.1⟩
  have hChart (h:Fin 2):CenteredChart.axesCLM (y h u)=inverseTuple (p h):=by
    change CenteredChart.axesCLM (fun i=>center (density d 1 (μ h j i (time 0 τ u))))=inverseTuple (p h)
    rw [hTime,hId h]
    exact (hParam h).2.2
  have hYc (h:Fin 2):yc h=inverseConfiguration (p h):=by
    have hRec:=OffsetErrors.configuration_reconstruction (y h u)
    rw [hChart h] at hRec
    change (fun i=>m h+inverseConfiguration (p h) i)=y h u at hRec
    funext i
    have hi:=congrFun hRec i
    dsimp only [yc]
    rw [←hi,add_sub_cancel_left]
  have hDelta:‖p 1-p 0‖=‖actualDelta‖:=by rw [hId 1,hId 0]
  have hRhs:‖fullRhs‖≤B:=by
    have hh:=hStatic Clinear p (fun h=>(hSmall h).1) (fun h=>(hSmall h).2)
      (SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1)
      (SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1)
      (SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1)
      hPhase.2.1 hPhase.2.2.1 hPhase.2.2.2.1 Hc Hn Hu e
    dsimp only [fullRhs,Q,Xr,phaseRate,phaseColumns,phaseResidual,B,K,group]
    simpa only [SourceCoarseShapeRate.central,←hYc 1,←hYc 0,add_assoc,hDelta] using hh
  have hJet:HasDerivAt (fun z=>path 1 z-path 0 z) (rho • fullRhs) sObs:=hFull.2.2.2.2.1
  have hRho:0≤rho:=(div_pos (Scales.tau_pos q L n) hτ).le
  have hVectorNorm:‖rho • fullRhs‖≤rho*B:=by
    rw [norm_smul,Real.norm_of_nonneg hRho]
    exact mul_le_mul_of_nonneg_left hRhs hRho
  have hAt:path 1 sObs-path 0 sObs=actualDelta:=by
    dsimp only [path,actualDelta]
    rw [hObs]
  refine ⟨hAt,hYc,hRhs,hJet,by rw [hJet.deriv];exact hVectorNorm,?_⟩
  intro ε hε
  let dP:=fun z=>path 1 z-path 0 z
  have hShift:HasDerivAt (fun h=>dP (sObs+h)) (rho • fullRhs) 0:=by
    have hAt:HasDerivAt dP (rho • fullRhs) (sObs+id (0:ℝ)):=by
      simpa only [id_eq,add_zero] using hJet
    simpa only [Function.comp_def,id_eq,add_zero,one_smul] using
      hAt.scomp 0 ((hasDerivAt_id (0:ℝ)).const_add sObs)
  have hSlope:=hShift.hasDerivWithinAt.limsup_slope_norm_le (s:=Ioi (0:ℝ))
    (hVectorNorm.trans_lt (lt_add_of_pos_right _ hε))
  filter_upwards [hSlope,self_mem_nhdsWithin] with h hh hpos
  change 0<h at hpos
  change (‖dP (sObs+h)‖-‖dP sObs‖)/h<rho*B+ε
  rw [div_eq_mul_inv,mul_comm]
  simpa only [sub_zero,add_zero,Real.norm_eq_abs,abs_of_pos hpos] using hh

end EulerLean.Patch.SelectedObservedCoarseSlopeHelper

namespace EulerLean.Patch.SelectedNthMeanBallGradientHelper
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex
open HierarchyNthSourceGradientClock HierarchyAlignedPositions
open HierarchyQuietSelectedLowerCoordinateC1
open scoped Topology ENNReal

private theorem nth_on_mean_ball {q L δ κ Λ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0<δ) (hδmax:δ≤1/64)
    {n:ℕ} (k:Fin n) {N:Fin 2→ℕ} (hnN:∀h,n≤N h)
    {H:Fin 2→ℝ} {Ω:Fin 2→ℝ→Plane→ℝ} {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h)
      (fun s=>canonicalVelocity (Ω h s)) (X h) (Y h))
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h m,m≤N h→∀i,Flow.ExactTransportOn (H h) (μ h m i) (μ₀ h m i) (X h))
    (h1:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) 1 volume)
    (hTop:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) ⊤ volume)
    (hpos:∀h m,m≤N h→∀i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ h m i y)
    (hmass:∀h m,m≤N h→∀i,(∫y:Plane,μ₀ h m i y)=1)
    (t:ℝ) (ht:∀h,t∈Icc (0:ℝ) (H h)) (Z:Fin 2→Plane)
    (hcarrier:∀h m,m≤N h→∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)→μ h m i t y=0)
    (hBall:2*Scales.d q L k≤δ*Scales.R L k)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→WeightedWienerSpace.Space ℤ):
    let b:=HierarchyAlignedSourceQuantitiesC1.configuration μ t
    let c:=fun h m=>SourceRigidResidual.mean (b h m)
    let ρ:=fun h i=>μ h n i t
    let U:=fun h=>HierarchyVelocitySplitting.configuration q L ConfigurationField.strength
      (fun m i=>μ h m i t) n
    let E:=coordinateMaximum q L κ Λ μ n Φ G t
    (∀h m,m≤N h→∀i,MemLp (μ h m i t) 1 volume ∧ MemLp (μ h m i t) ⊤ volume ∧
      (∀ᵐy∂(volume:Measure Plane),0≤μ h m i t y) ∧ (∫y:Plane,μ h m i t y)=1 ∧
      Integrable (fun x:Plane=>μ h m i t x • x) volume ∧
      Integrable (fun y:Plane=>CanonicalSpatialRescaling.density (Scales.d q L m) 1 (μ h m i t) y • y) volume ∧
      center (CanonicalSpatialRescaling.density (Scales.d q L m) 1 (μ h m i t))=
        (Scales.d q L m)⁻¹ • b h m i ∧
      b h m i∈Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)) ∧
    (∀h m,m≤N h→c h m∈Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)) ∧
    ∀z:Plane,‖z‖≤2→
      (∀h,c h k+Scales.d q L k • z∈
        Metric.closedBall (Z h+(Scales.R L k:Plane)) (2*δ*Scales.R L k)) ∧
      positionDifference L k (ρ 0) (ρ 1)
        (c 0 k+Scales.d q L k • z) (c 1 k+Scales.d q L k • z)=
        ‖alignedCenterDifference L b n k‖ ∧
      HierarchyNthSourceJetComparison.Comparison q L n k (ρ 0) (ρ 1)
        (c 0 k+Scales.d q L k • z) (c 1 k+Scales.d q L k • z) ∧
      Scales.tau q L n*‖fderiv ℝ (U 0) (c 0 k+Scales.d q L k • z)-
        fderiv ℝ (U 1) (c 1 k+Scales.d q L k • z)‖≤
        256*Scales.tau q L n*Scales.h L^Scales.beta q*E+
        16*Scales.positionRatio q L n^3*shapeDifference q L n (ρ 0) (ρ 1)+
        1408*Scales.eta q L n^2*varianceFactor q L n (ρ 0) (ρ 1):=by
  dsimp only
  let b:=HierarchyAlignedSourceQuantitiesC1.configuration μ t
  let c:=fun h m=>SourceRigidResidual.mean (b h m)
  let ρ:=fun h i=>μ h n i t
  have hBase:=HierarchyNthSourceMeanVelocityC1.at_time hq hL hScale hδ hδmax k.isLt hnN
    hflow μ μ₀ htr h1 hTop hpos hmass t ht Z hcarrier
  have hkN (h:Fin 2):(k:ℕ)≤N h:=k.isLt.le.trans (hnN h)
  refine ⟨hBase.1,hBase.2.1,?_⟩
  intro z hz
  let x:=fun h=>c h k+Scales.d q L k • z
  have hx (h:Fin 2):x h∈Metric.closedBall
      (Z h+(Scales.R L k:Plane)) (2*δ*Scales.R L k):=by
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    calc
      _≤‖c h k-(Z h+(Scales.R L k:Plane))‖+‖Scales.d q L k • z‖:=by
        dsimp only [x]
        rw [add_sub_right_comm]
        exact norm_add_le _ _
      _≤δ*Scales.R L k+Scales.d q L k*2:=add_le_add
        (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hBase.2.1 h k (hkN h))
        (by rw [norm_smul,Real.norm_of_nonneg (Scales.d_pos q L k).le]
            exact mul_le_mul_of_nonneg_left hz (Scales.d_pos q L k).le)
      _≤δ*Scales.R L k+δ*Scales.R L k:=add_le_add le_rfl
        ((mul_comm (Scales.d q L k) 2).le.trans hBall)
      _=2*δ*Scales.R L k:=by ring
  have hP:positionDifference L k (ρ 0) (ρ 1) (x 0) (x 1)=
      ‖alignedCenterDifference L b n k‖:=by
    have he:(x 0-mean (ρ 0))-(x 1-mean (ρ 1))=
        (c 0 k-mean (ρ 0))-(c 1 k-mean (ρ 1)):=by dsimp only [x];abel
    change ‖(x 0-mean (ρ 0))-(x 1-mean (ρ 1))‖/Scales.R L k=_
    rw [he]
    exact hBase.2.2.1
  have hGradient:=HierarchyNthSourceGradientClock.at_time hq hL hScale hδ hδmax k.isLt
    (fun h=>(hflow h).restrict (ht h).1 (ht h).2)
    (fun h i=>μ h n i) (fun h i=>μ₀ h n i)
    (fun h i=>(htr h n (hnN h) i).restrict (ht h).2)
    (fun h i=>h1 h n (hnN h) i) (fun h i=>hTop h n (hnN h) i)
    (fun h i=>hpos h n (hnN h) i) (fun h i=>hmass h n (hnN h) i)
    t ⟨(ht 0).1,le_rfl⟩ Z x (fun h i=>hcarrier h n (hnN h) i) hx
  refine ⟨hx,hP,hGradient.1,?_⟩
  have hE:‖alignedCenterDifference L b n k‖≤coordinateMaximum q L κ Λ μ n Φ G t:=
    HierarchyAlignedCenterRebase.center_le_coordinateMaximum μ Φ G t k
  have hCoeff:0≤256*Scales.tau q L n*Scales.h L^Scales.beta q:=
    mul_nonneg (mul_nonneg (by norm_num) (Scales.tau_pos q L n).le)
      (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hPaid:=hGradient.2
  rw [hP] at hPaid
  exact hPaid.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hE hCoeff) le_rfl) le_rfl)

end EulerLean.Patch.SelectedNthMeanBallGradientHelper

namespace EulerLean.Patch.SelectedNthMeanBallGradientHelper
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex FullChartSmooth
open CanonicalSpatialRescaling HierarchyNthSourceGradientClock HierarchyAlignedPositions
open HierarchyQuietSelectedLowerCoordinateC1 WeightedWienerSpace CircularMultiplier
open scoped Topology ENNReal

private theorem parameters_le_maximum {q L κ Λ:ℝ}
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) {n:ℕ}
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)(G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (t:ℝ)(k:Fin n):
    ‖actualParameters q L (μ 1) k (Φ k.castSucc 1) t-
      actualParameters q L (μ 0) k (Φ k.castSucc 0) t‖≤coordinateMaximum q L κ Λ μ n Φ G t:=by
  let b:=fun h j i=>center (μ h j i t)
  let D:=fun (j:Fin n) i=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j i 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j i 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let f:=fun j:Fin n=>max (Real.toNNReal ‖alignedCenterDifference L b n j‖)
    (max (Real.toNNReal ‖actualParameters q L (μ 1) j (Φ j.castSucc 1) t-
      actualParameters q L (μ 0) j (Φ j.castSucc 0) t‖)
      ((Finset.univ:Finset (Fin 4)).sup (fun i=>Real.toNNReal (D j i))))
  have hSup:Real.toNNReal ‖actualParameters q L (μ 1) k (Φ k.castSucc 1) t-
      actualParameters q L (μ 0) k (Φ k.castSucc 0) t‖≤Finset.univ.sup f:=
    (le_max_left _ _).trans ((le_max_right _ _).trans (Finset.le_sup (f:=f) (Finset.mem_univ k)))
  exact (Real.le_coe_toNNReal _).trans (show
      ((Real.toNNReal ‖actualParameters q L (μ 1) k (Φ k.castSucc 1) t-
      actualParameters q L (μ 0) k (Φ k.castSucc 0) t‖):ℝ)≤
        ((Finset.univ.sup f:NNReal):ℝ) from NNReal.coe_le_coe.mpr hSup)


def NthStaticBounds (Cs Cp Cc:ℝ):Prop:=
  (∀(p q:Parameters)(H K:Plane→Plane)(M D:ℝ),
    p.1∈smallSaddleBox→q.1∈smallSaddleBox→‖p.2.2‖≤1/16→‖q.2.2‖≤1/16→
    (∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ H x)→
    (∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ H x‖≤M)→
    (∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ (H-K) x)→
    (∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ (H-K) x‖≤D)→
    ‖SourceShapeProjection.projected p H-SourceShapeProjection.projected q K‖≤Cs*(M*‖p-q‖+D)) ∧
  (∀(p q:Parameters)(H K:Plane→Plane)(M D:ℝ),
    p.1∈smallSaddleBox→q.1∈smallSaddleBox→‖p.2.2‖≤1/16→‖q.2.2‖≤1/16→
    (∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ H x)→
    (∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ H x‖≤M)→
    (∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ (H-K) x)→
    (∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ (H-K) x‖≤D)→
    |SourcePhaseProjection.projected p H-SourcePhaseProjection.projected q K|≤Cp*(M*‖p-q‖+D)) ∧
  (∀ p q : Parameters,
    p.1 ∈ smallSaddleBox → q.1 ∈ smallSaddleBox →
    ‖p.2.2‖ ≤ 1/16 → ‖q.2.2‖ ≤ 1/16 →
    ‖inverseConfiguration p-inverseConfiguration q‖ ≤ Cc*‖p-q‖)

private def NthProjectionCapability (CnthShape CnthPhase CnthConfig:ℝ):Prop:=
  ∀ {q L δ κ Λ:ℝ} (_hq:3≤q) (_hL:Real.log 8≤L)
    (_hScale:Real.log 2≤3*Scales.alpha q*L) (_hδ:0<δ) (_hδmax:δ≤1/64)
    {n:ℕ} (k:Fin n) {N:Fin 2→ℕ} (_hnN:∀h,n≤N h)
    {H:Fin 2→ℝ} {Ω:Fin 2→ℝ→Plane→ℝ} {X Y:Fin 2→ℝ→Plane→Plane}
    (_hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h)
      (fun s=>canonicalVelocity (Ω h s)) (X h) (Y h))
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (_htr:∀h m,m≤N h→∀i,Flow.ExactTransportOn (H h) (μ h m i) (μ₀ h m i) (X h))
    (_h1:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) 1 volume)
    (_hTop:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) ⊤ volume)
    (_hpos:∀h m,m≤N h→∀i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ h m i y)
    (_hmass:∀h m,m≤N h→∀i,(∫y:Plane,μ₀ h m i y)=1)
    (t:ℝ) (_ht:∀h,t∈Icc (0:ℝ) (H h)) (Z:Fin 2→Plane)
    (_hcarrier:∀h m,m≤N h→∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)→μ h m i t y=0)
    (_hBall:2*Scales.d q L k≤δ*Scales.R L k)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→WeightedWienerSpace.Space ℤ),
    let b:=HierarchyAlignedSourceQuantitiesC1.configuration μ t
    let c:=fun h m=>SourceRigidResidual.mean (b h m)
    let d:=Scales.d q L k
    let p:=fun h=>actualParameters q L (μ h) k (Φ k.castSucc h) t
    (∀h,(p h).1∈smallSaddleBox ∧ ‖(p h).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density d 1 (μ h k i t)))=inverseTuple (p h))→
    let U:=fun h=>HierarchyVelocitySplitting.configuration q L ConfigurationField.strength
      (fun m i=>μ h m i t) n
    let F:=fun h (z:Plane)=>(Scales.tau q L n/d) • (U h (c h k+d • z)-U h (c h k))
    let y:=fun h i=>center (density d 1 (μ h k i t))
    let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
    let yc:=fun h i=>y h i-m h
    let A:=Scales.tau q L n*Scales.h L^Scales.beta q
    let E:=coordinateMaximum q L κ Λ μ n Φ G t
    let Q:=shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
    let V:=varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
    let D:=256*A*E+16*Scales.positionRatio q L n^3*Q+1408*Scales.eta q L n^2*V
    (∀h i,Integrable (fun x:Plane=>μ h k i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h k i t) x • x) volume ∧
      y h i=d⁻¹ • b h k i) ∧
    (∀h,m h=d⁻¹ • c h k) ∧ (∀h,yc h=inverseConfiguration (p h)) ∧
    (∀h,F h 0=0) ∧
    (∀z:Plane,‖z‖≤2→
      (∀h i,Integrable (fun w:Plane=>μ h n i t w • kernel (c h k+d • z-w)) volume ∧
        Integrable (fun w:Plane=>μ h n i t w • KernelGradient.gradient (c h k+d • z-w)) volume) ∧
      (∀h,HasFDerivAt (F h) (Scales.tau q L n • fderiv ℝ (U h) (c h k+d • z)) z ∧
        ‖fderiv ℝ (F h) z‖≤64*A) ∧
      HasFDerivAt (F 1-F 0) (Scales.tau q L n •
        (fderiv ℝ (U 1) (c 1 k+d • z)-fderiv ℝ (U 0) (c 0 k+d • z))) z ∧
      ‖fderiv ℝ (F 1-F 0) z‖≤D) ∧
    ‖p 1-p 0‖≤E ∧
    ‖SourceShapeProjection.projected (p 1) (F 1)-SourceShapeProjection.projected (p 0) (F 0)‖≤
      CnthShape*(320*A*E+16*Scales.positionRatio q L n^3*Q+1408*Scales.eta q L n^2*V) ∧
    |SourcePhaseProjection.projected (p 1) (F 1)-SourcePhaseProjection.projected (p 0) (F 0)|≤
      CnthPhase*(320*A*E+16*Scales.positionRatio q L n^3*Q+1408*Scales.eta q L n^2*V) ∧
    ‖SourceOffsetProjection.projected (yc 1) (F 1)-SourceOffsetProjection.projected (yc 0) (F 0)‖≤
      (128*CnthConfig+1024)*A*E+64*Scales.positionRatio q L n^3*Q+
        5632*Scales.eta q L n^2*V

private theorem exists_nth_projections :
    ∃CnthShape:ℝ,0<CnthShape ∧ ∃CnthPhase:ℝ,0<CnthPhase ∧
    ∃CnthConfig:ℝ,1≤CnthConfig ∧ NthStaticBounds CnthShape CnthPhase CnthConfig ∧ NthProjectionCapability CnthShape CnthPhase CnthConfig:=by
  obtain ⟨Cs,hCs,hShape⟩:=SourceShapeProjection.exists_bound
  obtain ⟨Cp,hCp,hPhase⟩:=SourcePhaseProjection.exists_bound
  obtain ⟨Cc,hCc,hConfig⟩:=SourceConfigurationDifference.exists_bound
  refine ⟨Cs,hCs,Cp,hCp,Cc,hCc,⟨hShape,hPhase,hConfig⟩,?_⟩
  intro q L δ κ Λ hq hL hScale hδ hδmax n k N hnN H Ω X Y hflow μ μ₀ htr h1 hTop hpos hmass
    t ht Z hcarrier hBall Φ G
  dsimp only
  let b:=HierarchyAlignedSourceQuantitiesC1.configuration μ t
  let c:=fun h m=>SourceRigidResidual.mean (b h m)
  let d:=Scales.d q L k
  let p:=fun h=>actualParameters q L (μ h) k (Φ k.castSucc h) t
  -- ONE actual raw query supplies probabilities and BOTH first rows before chart use.
  have hRaw:=nth_on_mean_ball (κ:=κ) (Λ:=Λ) hq hL hScale hδ hδmax k hnN hflow μ μ₀
    htr h1 hTop hpos hmass t ht Z hcarrier hBall Φ G
  have hkN (h:Fin 2):(k:ℕ)≤N h:=k.isLt.le.trans (hnN h)
  have hMom (h:Fin 2)(i:Fin 4):Integrable (fun x:Plane=>μ h k i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h k i t) x • x) volume ∧
      center (density d 1 (μ h k i t))=d⁻¹ • b h k i:=by
    have hh:=hRaw.1 h k (hkN h) i
    exact ⟨hh.2.2.2.2.1,hh.2.2.2.2.2.1,hh.2.2.2.2.2.2.1⟩
  intro hParam
  let U:=fun h=>HierarchyVelocitySplitting.configuration q L ConfigurationField.strength
    (fun m i=>μ h m i t) n
  let F:=fun h (z:Plane)=>(Scales.tau q L n/d) • (U h (c h k+d • z)-U h (c h k))
  let y:=fun h i=>center (density d 1 (μ h k i t))
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let yc:=fun h i=>y h i-m h
  let A:=Scales.tau q L n*Scales.h L^Scales.beta q
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  let Q:=shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let V:=varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let D:=256*A*E+16*Scales.positionRatio q L n^3*Q+1408*Scales.eta q L n^2*V
  have hd:0<d:=Scales.d_pos q L k
  have hτ:=Scales.tau_pos q L n
  have hA:0≤A:=mul_nonneg hτ.le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hMean (h:Fin 2):m h=d⁻¹ • c h k:=by
    dsimp only [m,c,SourceRigidResidual.mean,y]
    rw [(hMom h 0).2.2,(hMom h 1).2.2,(hMom h 2).2.2,(hMom h 3).2.2]
    simp only [Vortex.centroid,←smul_add,smul_div_assoc]
  have hY (h:Fin 2):yc h=inverseConfiguration (p h):=by
    have hRec:=OffsetErrors.configuration_reconstruction (y h)
    rw [(hParam h).2.2] at hRec
    change (fun i=>m h+inverseConfiguration (p h) i)=y h at hRec
    funext i
    dsimp only [yc]
    rw [←congrFun hRec i,add_sub_cancel_left]
  have hP:‖p 1-p 0‖≤E:=parameters_le_maximum μ Φ G t k
  have hFields (z:Plane)(hz:‖z‖≤2):
      (∀h i,Integrable (fun w:Plane=>μ h n i t w • kernel (c h k+d • z-w)) volume ∧
        Integrable (fun w:Plane=>μ h n i t w • KernelGradient.gradient (c h k+d • z-w)) volume) ∧
      (∀h,HasFDerivAt (F h) (Scales.tau q L n • fderiv ℝ (U h) (c h k+d • z)) z ∧
        ‖fderiv ℝ (F h) z‖≤64*A) ∧
      HasFDerivAt (F 1-F 0) (Scales.tau q L n •
        (fderiv ℝ (U 1) (c 1 k+d • z)-fderiv ℝ (U 0) (c 0 k+d • z))) z ∧
      ‖fderiv ℝ (F 1-F 0) z‖≤D:=by
    have hPoint:=hRaw.2.2 z hz
    have hAbs (h:Fin 2):=HierarchyNthSourceAbsoluteGradientC1.at_point hq hL hScale hδ.le hδmax k.isLt
      (fun i=>μ h n i t) (Z h) (c h k+d • z)
      (fun i=>memLp_one_iff_integrable.mp (hRaw.1 h n (hnN h) i).1)
      (fun i=>(hRaw.1 h n (hnN h) i).2.2.1)
      (fun i=>(hRaw.1 h n (hnN h) i).2.2.2.1)
      (fun i=>hcarrier h n (hnN h) i) (hPoint.1 h)
    have hUD (h:Fin 2):DifferentiableAt ℝ (U h) (c h k+d • z):=by
      fin_cases h
      · exact hPoint.2.2.1.2.1.differentiableAt
      · exact hPoint.2.2.1.2.2.1.differentiableAt
    have hFJet (h:Fin 2):HasFDerivAt (F h)
        (Scales.tau q L n • fderiv ℝ (U h) (c h k+d • z)) z:=by
      have hAffine:HasFDerivAt (fun w:Plane=>c h k+d • w)
          (d • ContinuousLinearMap.id ℝ Plane) z:=
        ((ContinuousLinearMap.id ℝ Plane).hasFDerivAt.const_smul d).const_add _
      have hh:=(((hUD h).hasFDerivAt.comp z hAffine).sub_const (U h (c h k))).const_smul
        (Scales.tau q L n/d)
      convert! hh using 1
      ext v
      simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
        map_smul,smul_smul,div_mul_cancel₀ _ hd.ne']
    have hFnorm (h:Fin 2):‖fderiv ℝ (F h) z‖≤64*A:=by
      rw [(hFJet h).fderiv,norm_smul,Real.norm_of_nonneg hτ.le]
      exact (hAbs h).2.2
    have hDiff:HasFDerivAt (F 1-F 0) (Scales.tau q L n •
        (fderiv ℝ (U 1) (c 1 k+d • z)-fderiv ℝ (U 0) (c 0 k+d • z))) z:=by
      simpa only [smul_sub] using (hFJet 1).sub (hFJet 0)
    refine ⟨fun h i=>(hAbs h).1 i,fun h=>⟨hFJet h,hFnorm h⟩,hDiff,?_⟩
    rw [hDiff.fderiv,norm_smul,Real.norm_of_nonneg hτ.le,norm_sub_rev]
    simpa only [D,A,mul_assoc] using hPoint.2.2.2
  have hAbs (h:Fin 2)(z:Plane)(hz:z∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (F h) z ∧ ‖fderiv ℝ (F h) z‖≤64*A:=by
    have hh:=(hFields z (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)).2.1 h
    exact ⟨hh.1.differentiableAt,hh.2⟩
  have hDiff (z:Plane)(hz:z∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (F 1-F 0) z ∧ ‖fderiv ℝ (F 1-F 0) z‖≤D:=by
    have hh:=hFields z (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)
    exact ⟨hh.2.2.1.differentiableAt,hh.2.2.2⟩
  have hD:0≤D:=(norm_nonneg _).trans (hDiff 0 (by simp)).2
  have hCommon:64*A*‖p 1-p 0‖+D≤
      320*A*E+16*Scales.positionRatio q L n^3*Q+1408*Scales.eta q L n^2*V:=by
    have hh:=mul_le_mul_of_nonneg_left hP (mul_nonneg (by norm_num:(0:ℝ)≤64) hA)
    dsimp only [D]
    nlinarith only [hh]
  have hS:=hShape (p 1) (p 0) (F 1) (F 0) (64*A) D
    (hParam 1).1 (hParam 0).1 (hParam 1).2.1 (hParam 0).2.1
    (fun z hz=>(hAbs 1 z hz).1) (fun z hz=>(hAbs 1 z hz).2)
    (fun z hz=>(hDiff z hz).1) (fun z hz=>(hDiff z hz).2)
  have hPh:=hPhase (p 1) (p 0) (F 1) (F 0) (64*A) D
    (hParam 1).1 (hParam 0).1 (hParam 1).2.1 (hParam 0).2.1
    (fun z hz=>(hAbs 1 z hz).1) (fun z hz=>(hAbs 1 z hz).2)
    (fun z hz=>(hDiff z hz).1) (fun z hz=>(hDiff z hz).2)
  have hPoints (h:Fin 2)(i:Fin 4):yc h i∈Metric.closedBall (0:Plane) 2:=by
    rw [hY h]
    have hp:=(hParam h).1
    have hAa:|((p h).1).1-1|≤1/16:=abs_le.mpr ⟨by linarith only [hp.1.1],by linarith only [hp.1.2]⟩
    have hU:|((p h).1).2.1|≤1/16:=abs_le.mpr ⟨by linarith only [hp.2.1.1],hp.2.1.2⟩
    have hV:|((p h).1).2.2|≤1/16:=abs_le.mpr ⟨by linarith only [hp.2.2.1],hp.2.2.2⟩
    simpa only [Metric.mem_closedBall,dist_zero_right,inverseConfiguration] using
      (CenteredGeometry.source_box_geometry _ _ _ _ _ hAa hU hV (hParam h).2.1).2.1 i
  have hConfigNorm:‖yc 1-yc 0‖≤Cc*‖p 1-p 0‖:=by
    rw [hY 1,hY 0]
    exact hConfig (p 1) (p 0) (hParam 1).1 (hParam 0).1 (hParam 1).2.1 (hParam 0).2.1
  have hO:=SourceOffsetProjection.comparison (hPoints 0) (hPoints 1)
    (fun z hz=>(hAbs 0 z hz).1) (fun z hz=>(hAbs 1 z hz).1)
    (mul_nonneg (by norm_num) hA) hD
    (fun z hz=>(hAbs 1 z hz).2) (fun z hz=>(hDiff z hz).2)
  refine ⟨hMom,hMean,hY,?_,hFields,hP,
    hS.trans (mul_le_mul_of_nonneg_left hCommon hCs.le),
    hPh.trans (mul_le_mul_of_nonneg_left hCommon hCp.le),?_⟩
  · intro h;simp only [smul_zero,add_zero,sub_self]
  · have hNorm:0≤64*A*‖yc 1-yc 0‖+2*D:=add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hA) (norm_nonneg _))
      (mul_nonneg (by norm_num) hD)
    have hBound:=hO.trans (mul_le_mul_of_nonneg_right SourceOffsetProjection.norm_Loff_le_two hNorm)
    have hConfigE:=hConfigNorm.trans (mul_le_mul_of_nonneg_left hP (zero_le_one.trans hCc))
    have hPaid:=hBound.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hConfigE (mul_nonneg (by norm_num) hA)) le_rfl)
      (by norm_num:(0:ℝ)≤2))
    exact hPaid.trans_eq (by dsimp only [D];ring)

end EulerLean.Patch.SelectedNthMeanBallGradientHelper

namespace EulerLean.Patch.SelectedNativePatchClockBridgeHelper
open Set MeasureTheory Euler Vortex ConfigurationField FullChartSmooth
open TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic CanonicalSpatialRescaling
open SourceNormalizationJetsC1 HierarchyMatchedLowerPointRemainderC1
open scoped ENNReal Topology

private theorem shape_patch_smul (p:FullChartSmooth.Parameters) (a:ℝ) (e:Configuration):
    HierarchySourceShapeResidualC1.patch p (a • e)=a • HierarchySourceShapeResidualC1.patch p e:=by
  unfold HierarchySourceShapeResidualC1.patch
  rw [map_smul,map_smul]

private theorem phase_patch_smul (p:FullChartSmooth.Parameters) (a:ℝ) (e:Configuration):
    HierarchySourcePhaseResidualC1.patch p (a • e)=a*HierarchySourcePhaseResidualC1.patch p e:=by
  unfold HierarchySourcePhaseResidualC1.patch
  rw [map_smul,SourcePhaseProjection.angular_smul]

private theorem native_observer_patch_at {q L T t κ Λ R M C τStar τObs:ℝ}
    {j:ℕ} (N:Fin 2→ℕ) (Ω:Fin 2→ℝ→Plane→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (G:Fin 4→Fin 2→ℝ→WeightedWienerSpace.Space ℤ)
    (ht:t∈Ioo (0:ℝ) T) (hClock:t/Scales.tau q L j≤τStar) (hObs:0<τObs)
    (hQuery:∀h,HierarchySourceFullParameterJetC1.OffsetQueryData q L 0 (t/Scales.tau q L j)
      j (N h) (Ω h) (μ h))
    (hPoint:PointRemainderData q L T κ Λ R M C (1/2) τStar N strength μ j G):
    let d:=Scales.d q L j
    let τ:=Scales.tau q L j
    let u:=t/τ
    let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h j)
    let un:=fun h=>velocity 0 τ d (fun s=>canonicalVelocity (Ω h s))
    let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
    let b:=fun h i s=>center (μ h j i s)
    let Vp:=fun h i s=>HierarchyVelocitySplitting.nonself q L (N h) j i strength (fun k l=>μ h k l s)
    let remote:=fun h s=>HierarchyExteriorFiniteGradient.field q L (N h) j strength (fun k l=>μ h k l s)
    let point:=fun h i s=>∑l∈Finset.univ.erase i,(Scales.Gamma q L j*strength l) • kernel (b h i s-b h l s)
    let r:=fun h i s=>(∫x:Plane,μ h j i s x • Vp h i s x)-(remote h s (b h i s)+point h i s)
    let e:=fun h i=>deriv (centroid (ν h i)) u-
      PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
    let eObs:=fun h i=>(τObs/d) • r h i t
    let rho:=τObs/τ
    (∀h i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
      Integrable (fun x:Plane=>ν h i u x • x) volume ∧
      centers (ν h) i u=d⁻¹ • b h i t) ∧
    (∀h,HierarchySourceFullParameterJetC1.OffsetQueryData q L 0 u j (N h) (Ω h) (μ h)) ∧
    PointRemainderData q L T κ Λ R M C (1/2) τStar N strength μ j G ∧
    (∀h i,Integrable (fun x:Plane=>μ h j i t x • Vp h i t x) volume ∧
      r h i t=deriv (centroid (μ h j i)) t-remote h t (b h i t)-point h i t) ∧
    (∀h i,e h i=(τ/d) • r h i t) ∧ (∀h,rho • e h=eObs h) ∧ 0≤rho ∧
    ∀p:Fin 2→FullChartSmooth.Parameters,
      rho • (HierarchySourceShapeResidualC1.patch (p 1) (e 1)-
        HierarchySourceShapeResidualC1.patch (p 0) (e 0))=
        HierarchySourceShapeResidualC1.patch (p 1) (eObs 1)-
          HierarchySourceShapeResidualC1.patch (p 0) (eObs 0) ∧
      rho*(HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-
        HierarchySourcePhaseResidualC1.patch (p 0) (e 0))=
        HierarchySourcePhaseResidualC1.patch (p 1) (eObs 1)-
          HierarchySourcePhaseResidualC1.patch (p 0) (eObs 0) ∧
      rho • SourceOffsetProjection.Loff (e 1-e 0)=SourceOffsetProjection.Loff (eObs 1-eObs 0):=by
  dsimp only
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let u:=t/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h j)
  let un:=fun h=>velocity 0 τ d (fun s=>canonicalVelocity (Ω h s))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let b:=fun h i s=>center (μ h j i s)
  let Vp:=fun h i s=>HierarchyVelocitySplitting.nonself q L (N h) j i strength (fun k l=>μ h k l s)
  let remote:=fun h s=>HierarchyExteriorFiniteGradient.field q L (N h) j strength (fun k l=>μ h k l s)
  let point:=fun h i s=>∑l∈Finset.univ.erase i,(Scales.Gamma q L j*strength l) • kernel (b h i s-b h l s)
  let r:=fun h i s=>(∫x:Plane,μ h j i s x • Vp h i s x)-(remote h s (b h i s)+point h i s)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let eObs:=fun h i=>(τObs/d) • r h i t
  let rho:=τObs/τ
  have hd:0<d:=Scales.d_pos q L j
  have hτ:0<τ:=Scales.tau_pos q L j
  have hTime:time 0 τ u=t:=by rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hTimeLiteral:time 0 (Scales.tau q L j) (t/Scales.tau q L j)=t:=hTime
  have hMom (h:Fin 2) (i:Fin 4):Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
      Integrable (fun x:Plane=>ν h i u x • x) volume ∧
      centers (ν h) i u=d⁻¹ • b h i t:=by
    have hh:=((hQuery h).1.2 i)
    exact ⟨by simpa only [hTimeLiteral] using hh.1,hh.2.1,by simpa only [hTimeLiteral, ClusterCorrectedTransport.centers] using hh.2.2.1⟩
  have hPhysical (h:Fin 2) (i:Fin 4):Integrable (fun x:Plane=>μ h j i t x • Vp h i t x) volume ∧
      r h i t=deriv (centroid (μ h j i)) t-remote h t (b h i t)-point h i t:=by
    have hp:=hPoint t ⟨ht.1.le,ht.2.le⟩ hClock i
    exact ⟨(hp.1 h).1,(hp.2.2.2 ht h).2⟩
  have hNative (h:Fin 2) (i:Fin 4):e h i=(τ/d) • r h i t:=by
    rw [(hPhysical h i).2]
    have hh:=((hQuery h).1.2 i).2.2.2.2.2.2.2.2
    simpa only [hTimeLiteral, ClusterCorrectedTransport.centers] using hh
  have hScaled (h:Fin 2):rho • e h=eObs h:=by
    funext i
    rw [Pi.smul_apply,hNative,smul_smul]
    congr 1
    dsimp only [rho]
    field_simp
  refine ⟨hMom,hQuery,hPoint,hPhysical,hNative,hScaled,(div_pos hObs hτ).le,?_⟩
  intro p
  refine ⟨?_,?_,?_⟩
  · rw [smul_sub,←shape_patch_smul,←shape_patch_smul,hScaled 1,hScaled 0]
  · rw [mul_sub,←phase_patch_smul,←phase_patch_smul,hScaled 1,hScaled 0]
  · rw [←map_smul,smul_sub,hScaled 1,hScaled 0]

end EulerLean.Patch.SelectedNativePatchClockBridgeHelper

namespace EulerLean.Patch.SelectedObservedProjectionGroupClockHelper
open MeasureTheory Euler CanonicalSpatialRescaling CorrectedEnergyStatic
open Vortex FullChartSmooth SourceNormalizationJetsC1 HierarchyNormalizedRemoteSplit

private theorem phase_projected_smul (p:Parameters) (r:ℝ) (H:Plane→Plane):
    SourcePhaseProjection.projected p (r • H)=r • SourcePhaseProjection.projected p H:=by
  unfold SourcePhaseProjection.projected
  rw [show (fun i=>(r • H) (inverseConfiguration p i))=
    r • (fun i=>H (inverseConfiguration p i)) from rfl,
    map_smul,SourcePhaseProjection.angular_smul,smul_eq_mul]

/-- The supplied physical weighted L1 rows are actual internal outputs of the
closed history. Normalized integrability and mean scaling are proved here. -/
private theorem field_clock_bridge {d τ τObs:ℝ} (hd:0<d) (hτ:0<τ)
    (μ:Fin 4→Plane→ℝ)
    (hFirst:∀i,Integrable (fun x:Plane=>μ i x • x) volume)
    (V:ℝ→Plane→Plane) (t:ℝ):
    let b:=fun i=>center (μ i)
    let c:=SourceRigidResidual.mean b
    let y:=fun i=>center (density d 1 (μ i))
    let m:=SourceRigidResidual.mean y
    let u:=t/τ
    let H:=centered 0 τ d V u m
    let Fobs:=fun z:Plane=>(τObs/d) • (V t (c+d • z)-V t c)
    (∀i,Integrable (fun x:Plane=>μ i x • x) volume ∧
      Integrable (fun y:Plane=>density d 1 (μ i) y • y) volume ∧
      y i=d⁻¹ • b i) ∧
    m=d⁻¹ • c ∧ time 0 τ u=t ∧
    Fobs=(τObs/τ) • H ∧
    (∀p:Parameters,SourceShapeProjection.projected p Fobs=
      (τObs/τ) • SourceShapeProjection.projected p H) ∧
    (∀p:Parameters,SourcePhaseProjection.projected p Fobs=
      (τObs/τ) • SourcePhaseProjection.projected p H) ∧
    ∀Y:ConfigurationField.Configuration,SourceOffsetProjection.projected Y Fobs=
      (τObs/τ) • SourceOffsetProjection.projected Y H :=by
  dsimp only
  let b:=fun i=>center (μ i)
  let c:=SourceRigidResidual.mean b
  let y:=fun i=>center (density d 1 (μ i))
  let m:=SourceRigidResidual.mean y
  let u:=t/τ
  let H:=centered 0 τ d V u m
  let Fobs:=fun z:Plane=>(τObs/d) • (V t (c+d • z)-V t c)
  -- The actual change of variables proves BOTH finiteness and centroid scaling.
  have hMom (i:Fin 4):Integrable (fun x:Plane=>μ i x • x) volume ∧
      Integrable (fun y:Plane=>density d 1 (μ i) y • y) volume ∧
      y i=d⁻¹ • b i:=⟨hFirst i,SpatialDensityMoments.first_moment hd (hFirst i)⟩
  have hMean:m=d⁻¹ • c:=by
    dsimp only [m,c,SourceRigidResidual.mean]
    rw [(hMom 0).2.2,(hMom 1).2.2,(hMom 2).2.2,(hMom 3).2.2]
    simp only [Vortex.centroid,←smul_add,smul_div_assoc]
  have hTime:time 0 τ u=t:=by
    simp only [time,zero_add,u,mul_div_cancel₀ _ hτ.ne']
  have hField:Fobs=(τObs/τ) • H:=by
    funext z
    dsimp only [Fobs,H,Pi.smul_apply,centered]
    simp only [hTime,hMean,smul_smul,mul_inv_cancel₀ hd.ne',one_smul,
      div_mul_div_cancel₀ hτ.ne']
  refine ⟨hMom,hMean,hTime,hField,?_,?_,?_⟩
  · intro p
    change SourceShapeProjection.projected p Fobs=_
    rw [hField,SourceShapeProjection.projected_smul]
  · intro p
    change SourcePhaseProjection.projected p Fobs=_
    rw [hField,phase_projected_smul]
  · intro Y
    change SourceOffsetProjection.projected Y Fobs=_
    rw [hField,SourceOffsetProjection.projected_smul]


/-- Exact paired signed projections at the original observing clock. -/
private theorem paired_group_clock {d τ τObs:ℝ} (hd:0<d) (hτ:0<τ) (hObs:0≤τObs)
    (μ:Fin 2→Fin 4→Plane→ℝ)
    (hFirst:∀h i,Integrable (fun x:Plane=>μ h i x • x) volume)
    (V:Fin 2→ℝ→Plane→Plane) (t:ℝ)
    (p:Fin 2→Parameters) (Y:Fin 2→ConfigurationField.Configuration):
    let c:=fun h=>SourceRigidResidual.mean (fun i=>center (μ h i))
    let m:=fun h=>SourceRigidResidual.mean (fun i=>center (density d 1 (μ h i)))
    let H:=fun h=>centered 0 τ d (V h) (t/τ) (m h)
    let F:=fun h (z:Plane)=>(τObs/d) • (V h t (c h+d • z)-V h t (c h))
    let rho:=τObs/τ
    let group:=fun W:Fin 2→Plane→Plane=>
      ‖SourceShapeProjection.projected (p 1) (W 1)-SourceShapeProjection.projected (p 0) (W 0)‖+
      |SourcePhaseProjection.projected (p 1) (W 1)-SourcePhaseProjection.projected (p 0) (W 0)|+
      ‖SourceOffsetProjection.projected (Y 1) (W 1)-SourceOffsetProjection.projected (Y 0) (W 0)‖
    (∀h i,Integrable (fun x:Plane=>μ h i x • x) volume ∧
      Integrable (fun y:Plane=>density d 1 (μ h i) y • y) volume ∧
      center (density d 1 (μ h i))=d⁻¹ • center (μ h i)) ∧
    (∀h,m h=d⁻¹ • c h) ∧
    (SourceShapeProjection.projected (p 1) (F 1)-SourceShapeProjection.projected (p 0) (F 0))=
      rho • (SourceShapeProjection.projected (p 1) (H 1)-SourceShapeProjection.projected (p 0) (H 0)) ∧
    (SourcePhaseProjection.projected (p 1) (F 1)-SourcePhaseProjection.projected (p 0) (F 0))=
      rho*(SourcePhaseProjection.projected (p 1) (H 1)-SourcePhaseProjection.projected (p 0) (H 0)) ∧
    (SourceOffsetProjection.projected (Y 1) (F 1)-SourceOffsetProjection.projected (Y 0) (F 0))=
      rho • (SourceOffsetProjection.projected (Y 1) (H 1)-SourceOffsetProjection.projected (Y 0) (H 0)) ∧
    rho*group H=group F:=by
  dsimp only
  let c:=fun h=>SourceRigidResidual.mean (fun i=>center (μ h i))
  let m:=fun h=>SourceRigidResidual.mean (fun i=>center (density d 1 (μ h i)))
  let H:=fun h=>centered 0 τ d (V h) (t/τ) (m h)
  let F:=fun h (z:Plane)=>(τObs/d) • (V h t (c h+d • z)-V h t (c h))
  let rho:=τObs/τ
  let group:=fun W:Fin 2→Plane→Plane=>
      ‖SourceShapeProjection.projected (p 1) (W 1)-SourceShapeProjection.projected (p 0) (W 0)‖+
      |SourcePhaseProjection.projected (p 1) (W 1)-SourcePhaseProjection.projected (p 0) (W 0)|+
      ‖SourceOffsetProjection.projected (Y 1) (W 1)-SourceOffsetProjection.projected (Y 0) (W 0)‖
  have hB (h:Fin 2):=field_clock_bridge (τObs:=τObs) hd hτ (μ h) (hFirst h) (V h) t
  have hRho:0≤rho:=div_nonneg hObs hτ.le
  have hS:SourceShapeProjection.projected (p 1) (F 1)-SourceShapeProjection.projected (p 0) (F 0)=
      rho • (SourceShapeProjection.projected (p 1) (H 1)-SourceShapeProjection.projected (p 0) (H 0)):=by
    rw [(hB 1).2.2.2.2.1 (p 1),(hB 0).2.2.2.2.1 (p 0),smul_sub]
  have hP:SourcePhaseProjection.projected (p 1) (F 1)-SourcePhaseProjection.projected (p 0) (F 0)=
      rho*(SourcePhaseProjection.projected (p 1) (H 1)-SourcePhaseProjection.projected (p 0) (H 0)):=by
    rw [(hB 1).2.2.2.2.2.1 (p 1),(hB 0).2.2.2.2.2.1 (p 0),smul_eq_mul,smul_eq_mul,mul_sub]
  have hO:SourceOffsetProjection.projected (Y 1) (F 1)-SourceOffsetProjection.projected (Y 0) (F 0)=
      rho • (SourceOffsetProjection.projected (Y 1) (H 1)-SourceOffsetProjection.projected (Y 0) (H 0)):=by
    rw [(hB 1).2.2.2.2.2.2 (Y 1),(hB 0).2.2.2.2.2.2 (Y 0),smul_sub]
  refine ⟨fun h=>(hB h).1,fun h=>(hB h).2.1,hS,hP,hO,?_⟩
  rw [hS,hP,hO,norm_smul,norm_smul,Real.norm_of_nonneg hRho,abs_mul,abs_of_nonneg hRho]
  ring

end EulerLean.Patch.SelectedObservedProjectionGroupClockHelper

namespace EulerLean.Patch.SelectedCoarseOffsetPatchPaymentHelper
open Set MeasureTheory Euler Vortex FullChartSmooth TransportMoment CorrectedEnergyStatic
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedLowerCoordinateC1
open HierarchyMatchedLowerPointRemainderC1
open scoped ENNReal Topology

private theorem coarse_l384_payment
    {q L T κ Λ τStar Cy Cphase Ccompare R M C:ℝ} {n:ℕ}
    (hCy:0≤Cy) (hM:0≤M) (hC:0≤C)
    (N:Fin 2→ℕ) (ε:Fin 4→ℝ) (hε:∀l,|ε l|=1)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (j:Fin n) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (hClock:∀k:Fin n,t/Scales.tau q L k≤τStar):
    let d:=Scales.d q L j
    let τ:=Scales.tau q L j
    let τn:=Scales.tau q L n
    let η:=Scales.eta q L j
    let a:=Scales.a q L j
    let ell:=d/4
    let b:=fun h k i=>center (μ h k i t)
    let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L (N h) j i ε (fun k l=>μ h k l u)
    let A:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i)
      (fun u=>center (μ 0 j i u)) (fun u=>center (μ 1 j i u)) t
    let D:=fun l=>wienerNorm (κ/2-Λ*(t/τ)) 1
      (coefficients (weight (κ/4) 1) (G j l 0 ((t/τ)/η^2)-G j l 1 ((t/τ)/η^2)))
    let B:=fun i=>C*η^2*((d/τ)*M*D i+d*η^2*A i)
    let position:=fun i l=>‖(b 0 j i-b 0 j l)-(b 1 j i-b 1 j l)‖
    let L384:=fun i=>B i+∑l∈Finset.univ.erase i,|Scales.Gamma q L j*ε l| *
      ((4224*a^2/ell^3)*D l+(384*a^2/ell^4)*position i l)
    let E:=coordinateMaximum q L κ Λ μ n Φ G t
    let p:=fun h=>actualParameters q L (μ h) j (Φ j.castSucc h) t
    let Cabs:=4*HierarchyCentroidAverage.hessianConstant (1/2)+256/(1/2:ℝ)^3
    (τn/d)*(∑i:Fin 4,L384 i)≤
      (4*C*M+3244032+2359296*Cy)*(τn/τ)*η^2*E+C*τn*η^4*(∑i:Fin 4,A i) ∧
    (τn/d)*(∑i:Fin 4,L384 i)+Cabs*(τn/τ)*η^2*‖p 1-p 0‖≤
      (4*C*M+3244032+2359296*Cy+Cabs)*(τn/τ)*η^2*E+C*τn*η^4*(∑i:Fin 4,A i):=by
  dsimp only
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let τn:=Scales.tau q L n
  let η:=Scales.eta q L j
  let a:=Scales.a q L j
  let ell:=d/4
  let b:=fun h k i=>center (μ h k i t)
  let Y:=fun h i=>HierarchyAlignedPositions.normalizedPosition q L b h j i
  let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L (N h) j i ε (fun k l=>μ h k l u)
  let A:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i)
    (fun u=>center (μ 0 j i u)) (fun u=>center (μ 1 j i u)) t
  let D:=fun l=>wienerNorm (κ/2-Λ*(t/τ)) 1
    (coefficients (weight (κ/4) 1) (G j l 0 ((t/τ)/η^2)-G j l 1 ((t/τ)/η^2)))
  let B:=fun i=>C*η^2*((d/τ)*M*D i+d*η^2*A i)
  let position:=fun i l=>‖(b 0 j i-b 0 j l)-(b 1 j i-b 1 j l)‖
  let L384:=fun i=>B i+∑l∈Finset.univ.erase i,|Scales.Gamma q L j*ε l| *
    ((4224*a^2/ell^3)*D l+(384*a^2/ell^4)*position i l)
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  let p:=fun h=>actualParameters q L (μ h) j (Φ j.castSucc h) t
  let Cabs:=4*HierarchyCentroidAverage.hessianConstant (1/2)+256/(1/2:ℝ)^3
  have hd:0<d:=Scales.d_pos q L j
  have hτ:0<τ:=Scales.tau_pos q L j
  have hτn:0<τn:=Scales.tau_pos q L n
  have hRow:=(hActual t ht hClock).1
  have hP:‖p 1-p 0‖≤E:=(hRow.2.2.2.2.2.1 j).2
  have hD (l:Fin 4):D l≤E:=(hRow.2.2.2.2.1 j l).2
  have hDy (l:Fin 4):‖Y 0 l-Y 1 l‖≤Cy*E:=
    (hRow.2.2.1 j l).trans (mul_le_mul_of_nonneg_left hP hCy)
  have hPos (i l:Fin 4):position i l≤2*d*Cy*E:=by
    have he:(b 0 j i-b 0 j l)-(b 1 j i-b 1 j l)=
        d • ((Y 0 i-Y 1 i)-(Y 0 l-Y 1 l)):=by
      rw [sub_sub_sub_comm,HierarchyAlignedPositions.pair_difference q L b n j j i l,
        add_sub_add_left_eq_sub,←smul_sub]
    dsimp only [position]
    rw [he,norm_smul,Real.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hDy i) (hDy l))) hd.le).trans_eq (by ring)
  have hCoeff1:Scales.Gamma q L j*(4224*a^2/ell^3)=270336*(d/τ)*η^2:=by
    dsimp only [a,ell,τ,Scales.a,Scales.tau,d]
    field_simp [(Scales.d_pos q L j).ne',(Scales.Gamma_pos q L j).ne']
    ring
  have hCoeff2:Scales.Gamma q L j*(384*a^2/ell^4)=98304*η^2/τ:=by
    dsimp only [a,ell,τ,Scales.a,Scales.tau,d]
    field_simp [(Scales.d_pos q L j).ne',(Scales.Gamma_pos q L j).ne']
    ring
  let pairCap:=(270336+196608*Cy)*(d/τ)*η^2*E
  have hPair (i l:Fin 4):|Scales.Gamma q L j*ε l| *
      ((4224*a^2/ell^3)*D l+(384*a^2/ell^4)*position i l)≤pairCap:=by
    rw [abs_mul,abs_of_pos (Scales.Gamma_pos q L j),hε l,mul_one,mul_add,
      ←mul_assoc,←mul_assoc,hCoeff1,hCoeff2]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (hD l) (by positivity))
      (mul_le_mul_of_nonneg_left (hPos i l) (by positivity))).trans_eq (by dsimp only [pairCap];ring)
  have hPairSum (i:Fin 4):
      (∑l∈Finset.univ.erase i,|Scales.Gamma q L j*ε l| *
        ((4224*a^2/ell^3)*D l+(384*a^2/ell^4)*position i l))≤3*pairCap:=by
    calc
      _≤∑_l∈Finset.univ.erase i,pairCap:=Finset.sum_le_sum fun l _=>hPair i l
      _=3*pairCap:=by simp
  have hBase (i:Fin 4):B i≤C*η^2*((d/τ)*M*E+d*η^2*A i):=
    mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hD i) (by positivity)) le_rfl) (by positivity)
  have hSum:(∑i:Fin 4,L384 i)≤
      4*(C*η^2*((d/τ)*M*E))+C*d*η^4*(∑i:Fin 4,A i)+12*pairCap:=by
    calc
      _≤∑i:Fin 4,(C*η^2*((d/τ)*M*E+d*η^2*A i)+3*pairCap):=
        Finset.sum_le_sum fun i _=>add_le_add (hBase i) (hPairSum i)
      _=4*(C*η^2*((d/τ)*M*E))+C*d*η^4*(∑i:Fin 4,A i)+12*pairCap:=by
        simp only [mul_add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul,←Finset.mul_sum]
        ring
  have hMain:(τn/d)*(∑i:Fin 4,L384 i)≤
      (4*C*M+3244032+2359296*Cy)*(τn/τ)*η^2*E+C*τn*η^4*(∑i:Fin 4,A i):=by
    apply (mul_le_mul_of_nonneg_left hSum (div_pos hτn hd).le).trans_eq
    dsimp only [pairCap]
    field_simp [hd.ne',hτ.ne']
    ring
  refine ⟨hMain,?_⟩
  have hAbs:0≤Cabs:=by
    dsimp only [Cabs,HierarchyCentroidAverage.hessianConstant]
    positivity
  exact (add_le_add hMain (mul_le_mul_of_nonneg_left hP (by positivity))).trans_eq (by ring)

/-- Only an output consumer of actual point remainder/coordinate packets. -/
private theorem offset_patch_coarse_at
    {q L T κ Λ τStar Cy Cphase Ccompare R M C:ℝ} {n:ℕ}
    (hCy:0≤Cy) (hM:0≤M) (hC:0≤C)
    (N:Fin 2→ℕ) (ε:Fin 4→ℝ) (hε:∀l,|ε l|=1)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (j:Fin n)
    (hPoint:PointRemainderData q L T κ Λ R M C (1/2) τStar N ε μ j (G j))
    (t:ℝ) (ht:t∈Icc (0:ℝ) T) (hClock:∀k:Fin n,t/Scales.tau q L k≤τStar):
    let d:=Scales.d q L j
    let τ:=Scales.tau q L j
    let τn:=Scales.tau q L n
    let η:=Scales.eta q L j
    let b:=fun h i u=>center (μ h j i u)
    let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L (N h) j i ε (fun k l=>μ h k l u)
    let remote:=fun h u=>HierarchyExteriorFiniteGradient.field q L (N h) j ε (fun k l=>μ h k l u)
    let point:=fun h i u=>∑l∈Finset.univ.erase i,(Scales.Gamma q L j*ε l) • kernel (b h i u-b h l u)
    let r:=fun h i u=>(∫x:Plane,μ h j i u x • Vp h i u x)-(remote h u (b h i u)+point h i u)
    let eObs:=fun h i=>(τn/d) • r h i t
    let A:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i) (b 0 i) (b 1 i) t
    let E:=coordinateMaximum q L κ Λ μ n Φ G t
    PointRemainderData q L T κ Λ R M C (1/2) τStar N ε μ j (G j) ∧
    (∀h i,Integrable (fun x:Plane=>μ h j i t x • Vp h i t x) volume) ∧
    ‖SourceOffsetProjection.Loff (eObs 1-eObs 0)‖≤
      2*((4*C*M+3244032+2359296*Cy)*(τn/τ)*η^2*E+C*τn*η^4*(∑i:Fin 4,A i)):=by
  dsimp only
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let τn:=Scales.tau q L n
  let η:=Scales.eta q L j
  let a:=Scales.a q L j
  let ell:=d/4
  let b:=fun h i u=>center (μ h j i u)
  let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L (N h) j i ε (fun k l=>μ h k l u)
  let remote:=fun h u=>HierarchyExteriorFiniteGradient.field q L (N h) j ε (fun k l=>μ h k l u)
  let point:=fun h i u=>∑l∈Finset.univ.erase i,(Scales.Gamma q L j*ε l) • kernel (b h i u-b h l u)
  let r:=fun h i u=>(∫x:Plane,μ h j i u x • Vp h i u x)-(remote h u (b h i u)+point h i u)
  let eObs:=fun h i=>(τn/d) • r h i t
  let A:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i) (b 0 i) (b 1 i) t
  let D:=fun l=>wienerNorm (κ/2-Λ*(t/τ)) 1
    (coefficients (weight (κ/4) 1) (G j l 0 ((t/τ)/η^2)-G j l 1 ((t/τ)/η^2)))
  let B:=fun i=>C*η^2*((d/τ)*M*D i+d*η^2*A i)
  let position:=fun i l=>‖(b 0 i t-b 0 l t)-(b 1 i t-b 1 l t)‖
  let L384:=fun i=>B i+∑l∈Finset.univ.erase i,|Scales.Gamma q L j*ε l| *
    ((4224*a^2/ell^3)*D l+(384*a^2/ell^4)*position i l)
  have hd:0<d:=Scales.d_pos q L j
  have hτn:0<τn:=Scales.tau_pos q L n
  have hRem (i:Fin 4):=hPoint t ht (hClock j) i
  have hF (i:Fin 4):‖r 0 i t-r 1 i t‖≤L384 i:=by
    have hell:(1/2:ℝ)*Scales.d q L j/2=ell:=by dsimp only [ell,d];ring
    simpa only [hell] using (hRem i).2.2.1
  have hFn (i:Fin 4):0≤L384 i:=(norm_nonneg _).trans (hF i)
  have hRF:‖(fun i:Fin 4=>r 0 i t)-(fun i:Fin 4=>r 1 i t)‖≤∑i,L384 i:=by
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _=>hFn i)).mpr
    intro i
    exact (hF i).trans (Finset.single_le_sum (fun i _=>hFn i) (Finset.mem_univ i))
  have hE:‖eObs 1-eObs 0‖≤(τn/d)*(∑i,L384 i):=by
    rw [norm_sub_rev]
    change ‖(τn/d) • (fun i:Fin 4=>r 0 i t)-(τn/d) • (fun i:Fin 4=>r 1 i t)‖≤_
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (div_pos hτn hd).le]
    exact mul_le_mul_of_nonneg_left hRF (div_pos hτn hd).le
  have hPaid:=coarse_l384_payment (R:=R) hCy hM hC N ε hε μ Φ G hActual j t ht hClock
  refine ⟨hPoint,fun h i=>((hRem i).1 h).1,?_⟩
  calc
    _≤‖SourceOffsetProjection.Loff‖*‖eObs 1-eObs 0‖:=SourceOffsetProjection.Loff.le_opNorm _
    _≤2*‖eObs 1-eObs 0‖:=mul_le_mul_of_nonneg_right SourceOffsetProjection.norm_Loff_le_two (norm_nonneg _)
    _≤2*((τn/d)*(∑i,L384 i)):=mul_le_mul_of_nonneg_left hE (by norm_num)
    _≤_:=mul_le_mul_of_nonneg_left hPaid.1 (by norm_num)

end EulerLean.Patch.SelectedCoarseOffsetPatchPaymentHelper

namespace EulerLean.Patch.SelectedThreeProjectionGroupHelper
open Set Vortex FullChartSmooth

private def NthStaticBounds (Cs Cp Cc:ℝ):Prop:=
  (∀(p q:Parameters)(H K:Plane→Plane)(M D:ℝ),
    p.1∈smallSaddleBox→q.1∈smallSaddleBox→‖p.2.2‖≤1/16→‖q.2.2‖≤1/16→
    (∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ H x)→
    (∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ H x‖≤M)→
    (∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ (H-K) x)→
    (∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ (H-K) x‖≤D)→
    ‖SourceShapeProjection.projected p H-SourceShapeProjection.projected q K‖≤Cs*(M*‖p-q‖+D)) ∧
  (∀(p q:Parameters)(H K:Plane→Plane)(M D:ℝ),
    p.1∈smallSaddleBox→q.1∈smallSaddleBox→‖p.2.2‖≤1/16→‖q.2.2‖≤1/16→
    (∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ H x)→
    (∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ H x‖≤M)→
    (∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ (H-K) x)→
    (∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ (H-K) x‖≤D)→
    |SourcePhaseProjection.projected p H-SourcePhaseProjection.projected q K|≤Cp*(M*‖p-q‖+D)) ∧
  (∀ p q : Parameters,
    p.1 ∈ smallSaddleBox → q.1 ∈ smallSaddleBox →
    ‖p.2.2‖ ≤ 1/16 → ‖q.2.2‖ ≤ 1/16 →
    ‖inverseConfiguration p-inverseConfiguration q‖ ≤ Cc*‖p-q‖)

private theorem projection_group_bound {Cs Cp Cc M D:ℝ}
    (hStatic:NthStaticBounds Cs Cp Cc)
    (p1 p0:Parameters)(F1 F0:Plane→Plane)
    (hp1:p1.1∈smallSaddleBox)(hp0:p0.1∈smallSaddleBox)
    (hξ1:‖p1.2.2‖≤1/16)(hξ0:‖p0.2.2‖≤1/16)
    (hM:0≤M)(hD:0≤D)
    (hF1:∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ F1 x)
    (hF0:∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ F0 x)
    (hFM:∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ F1 x‖≤M)
    (hFD:∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ (F1-F0) x‖≤D):
    let Δ:=‖p1-p0‖
    let Y1:=inverseConfiguration p1
    let Y0:=inverseConfiguration p0
    let S:=‖SourceShapeProjection.projected p1 F1-SourceShapeProjection.projected p0 F0‖
    let P:=|SourcePhaseProjection.projected p1 F1-SourcePhaseProjection.projected p0 F0|
    let X:=‖SourceOffsetProjection.projected Y1 F1-SourceOffsetProjection.projected Y0 F0‖
    S≤Cs*(M*Δ+D) ∧ P≤Cp*(M*Δ+D) ∧
    X≤2*Cc*M*Δ+4*D ∧
    S+P+X≤(Cs+Cp+2*Cc)*M*Δ+(Cs+Cp+4)*D:=by
  dsimp only
  have hDiff (x:Plane)(hx:x∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (F1-F0) x:=(hF1 x hx).sub (hF0 x hx)
  have hS:=hStatic.1 p1 p0 F1 F0 M D hp1 hp0 hξ1 hξ0 hF1 hFM hDiff hFD
  have hP:=hStatic.2.1 p1 p0 F1 F0 M D hp1 hp0 hξ1 hξ0 hF1 hFM hDiff hFD
  have hConfig:=hStatic.2.2 p1 p0 hp1 hp0 hξ1 hξ0
  have hPoints (p:Parameters)(hp:p.1∈smallSaddleBox)(hξ:‖p.2.2‖≤1/16)(i:Fin 4):
      inverseConfiguration p i∈Metric.closedBall (0:Plane) 2:=by
    have hA:|p.1.1-1|≤1/16:=abs_le.mpr ⟨by linarith only [hp.1.1],by linarith only [hp.1.2]⟩
    have hU:|p.1.2.1|≤1/16:=abs_le.mpr ⟨by linarith only [hp.2.1.1],hp.2.1.2⟩
    have hV:|p.1.2.2|≤1/16:=abs_le.mpr ⟨by linarith only [hp.2.2.1],hp.2.2.2⟩
    simpa only [Metric.mem_closedBall,dist_zero_right,inverseConfiguration] using
      (CenteredGeometry.source_box_geometry _ _ _ _ _ hA hU hV hξ).2.1 i
  have hOffset:=SourceOffsetProjection.comparison (hPoints p0 hp0 hξ0) (hPoints p1 hp1 hξ1)
    hF0 hF1 hM hD hFM hFD
  have hNonneg:0≤M*‖inverseConfiguration p1-inverseConfiguration p0‖+2*D:=
    add_nonneg (mul_nonneg hM (norm_nonneg _)) (mul_nonneg (by norm_num) hD)
  have hX:‖SourceOffsetProjection.projected (inverseConfiguration p1) F1-
      SourceOffsetProjection.projected (inverseConfiguration p0) F0‖≤
      2*Cc*M*‖p1-p0‖+4*D:=by
    calc
      _≤‖SourceOffsetProjection.Loff‖*(M*‖inverseConfiguration p1-inverseConfiguration p0‖+2*D):=hOffset
      _≤2*(M*‖inverseConfiguration p1-inverseConfiguration p0‖+2*D):=
        mul_le_mul_of_nonneg_right SourceOffsetProjection.norm_Loff_le_two hNonneg
      _≤2*(M*(Cc*‖p1-p0‖)+2*D):=mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hConfig hM) le_rfl) (by norm_num)
      _=2*Cc*M*‖p1-p0‖+4*D:=by ring
  refine ⟨hS,hP,hX,?_⟩
  exact ((add_le_add (add_le_add hS hP) hX).trans_eq (by ring))

end EulerLean.Patch.SelectedThreeProjectionGroupHelper

namespace EulerLean.Patch.HierarchyQuietSelectedCoarseSlopeC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField FullChartSmooth
open TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic CanonicalSpatialRescaling
open SourceNormalizationJetsC1 HierarchyMatchedLowerPointRemainderC1
open scoped ENNReal Topology

private theorem native_patch_group_clock_at {q L T t κ Λ R M C τStar τObs:ℝ}
    {j:ℕ} (N:Fin 2→ℕ) (Ω:Fin 2→ℝ→Plane→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (G:Fin 4→Fin 2→ℝ→WeightedWienerSpace.Space ℤ)
    (ht:t∈Ioo (0:ℝ) T) (hClock:t/Scales.tau q L j≤τStar) (hObs:0<τObs)
    (hQuery:∀h,HierarchySourceFullParameterJetC1.OffsetQueryData q L 0 (t/Scales.tau q L j)
      j (N h) (Ω h) (μ h))
    (hPoint:PointRemainderData q L T κ Λ R M C (1/2) τStar N strength μ j G) (p:Fin 2→FullChartSmooth.Parameters):
    let d:=Scales.d q L j
    let τ:=Scales.tau q L j
    let u:=t/τ
    let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h j)
    let un:=fun h=>velocity 0 τ d (fun s=>canonicalVelocity (Ω h s))
    let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
    let b:=fun h i s=>center (μ h j i s)
    let Vp:=fun h i s=>HierarchyVelocitySplitting.nonself q L (N h) j i strength (fun k l=>μ h k l s)
    let remote:=fun h s=>HierarchyExteriorFiniteGradient.field q L (N h) j strength (fun k l=>μ h k l s)
    let point:=fun h i s=>∑l∈Finset.univ.erase i,(Scales.Gamma q L j*strength l) • kernel (b h i s-b h l s)
    let r:=fun h i s=>(∫x:Plane,μ h j i s x • Vp h i s x)-(remote h s (b h i s)+point h i s)
    let e:=fun h i=>deriv (centroid (ν h i)) u-
      PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
    let eObs:=fun h i=>(τObs/d) • r h i t
    let rho:=τObs/τ
    let patchGroup:=fun E:Fin 2→Configuration=>
      ‖HierarchySourceShapeResidualC1.patch (p 1) (E 1)-HierarchySourceShapeResidualC1.patch (p 0) (E 0)‖+
      |HierarchySourcePhaseResidualC1.patch (p 1) (E 1)-HierarchySourcePhaseResidualC1.patch (p 0) (E 0)|+
      ‖SourceOffsetProjection.Loff (E 1-E 0)‖
    rho*patchGroup e=patchGroup eObs:=by
  dsimp only
  have hN:=SelectedNativePatchClockBridgeHelper.native_observer_patch_at N Ω μ G ht hClock hObs hQuery hPoint
  have hRho:0≤τObs/Scales.tau q L j:=hN.2.2.2.2.2.2.1
  have hActions:=hN.2.2.2.2.2.2.2 p
  rw [←hActions.1,←hActions.2.1,←hActions.2.2,
    norm_smul,norm_smul,Real.norm_of_nonneg hRho,abs_mul,abs_of_nonneg hRho]
  ring

end EulerLean.Patch.HierarchyQuietSelectedCoarseSlopeC1

/-! PHYSICAL_SLOPE_DRAFT_START -/
namespace EulerLean.Patch.HierarchyQuietSelectedCoarseSlopeC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open CanonicalSpatialRescaling CorrectedEnergyStatic Vortex ConfigurationField FullChartSmooth
open HierarchyNormalizedRemoteSplit HierarchyCommonObserverRemoteSplit
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedCoarseComparisonC1
open HierarchyMatchedLowerPointRemainderC1
open scoped ENNReal Topology

def ObservedPhysicalSlopeData (q L t tinObs sObs Ccentral CqShape CqPhase Clinear:ℝ) (j n N:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (Φ:Fin 2→ℝ→ℝ):Prop:=
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let u:=t/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h j)
  let un:=fun h=>velocity 0 τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h s i=>centers (ν h) i s
  let γ:=fun h s=>CenteredChart.axesCLM (y h s)
  let Θ:=fun h s=>Φ h (time 0 τ s)
  let p:Fin 2→Parameters:=fun h=>
    ((Intrinsic.A (γ h u).1.1 (γ h u).1.2,ActualSaddle.U (γ h u).1.1 (γ h u).1.2,
      ActualSaddle.V (γ h u).1.1 (γ h u).1.2),(Θ h u,(γ h u).2))
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let yc:=fun h i=>y h u i-m h
  let Hc:=fun h=>centered 0 τ d (commonLower q L n j strength (μ h)) u (m h)
  let Hn:=fun h=>if j<n then centered 0 τ d
    (fun t x=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ h k i t) n x) u (m h) else 0
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) u (m h)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let Q:Fin 2→SourceShapeProjection.Shape:=fun h=>
    (0,coordinateRate (p h).1*(p h).1.2.1,-coordinateRate (p h).1*(p h).1.2.2)+
      SourceQuadraticShapeDifference.coordinateError (p h)+
      SourceShapeProjection.projected (p h) (Hc h)+SourceShapeProjection.projected (p h) (Hn h)+
      SourceShapeProjection.projected (p h) (Hu h)+HierarchySourceShapeResidualC1.patch (p h) (e h)
  let Xr:=fun h=>SourceOffsetProjection.projected (yc h) (Hc h)+
    SourceOffsetProjection.projected (yc h) (Hn h)+SourceOffsetProjection.projected (yc h) (Hu h)+
    SourceOffsetProjection.Loff (e h)
  let phaseResidual:=(SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0))+
    (SourcePhaseProjection.projected (p 1) (Hc 1)-SourcePhaseProjection.projected (p 0) (Hc 0))+
    (SourcePhaseProjection.projected (p 1) (Hn 1)-SourcePhaseProjection.projected (p 0) (Hn 0))+
    (SourcePhaseProjection.projected (p 1) (Hu 1)-SourcePhaseProjection.projected (p 0) (Hu 0))+
    (HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0))
  let phaseColumns:=SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1*((p 1).1.1-(p 0).1.1)+
    SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1*((p 1).1.2.1-(p 0).1.2.1)+
    SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1*((p 1).1.2.2-(p 0).1.2.2)
  let phaseRate:=phaseColumns+phaseResidual
  let rho:=Scales.tau q L n/τ
  let fullRhs:Parameters:=(Q 1-Q 0,(phaseRate,Xr 1-Xr 0))
  let path:=fun h z=>actualParameters q L (μ h) j (Φ h) (time tinObs (Scales.tau q L n) z)
  let group:=fun H:Fin 2→Plane→Plane=>
    ‖SourceShapeProjection.projected (p 1) (H 1)-SourceShapeProjection.projected (p 0) (H 0)‖+
    |SourcePhaseProjection.projected (p 1) (H 1)-SourcePhaseProjection.projected (p 0) (H 0)|+
    ‖SourceOffsetProjection.projected (yc 1) (H 1)-SourceOffsetProjection.projected (yc 0) (H 0)‖
  let K:=Ccentral+3*Clinear+(33/256)*(CqShape+CqPhase)
  let actualDelta:=actualParameters q L (μ 1) j (Φ 1) t-actualParameters q L (μ 0) j (Φ 0) t
  let b:=fun h i=>center (μ h j i t)
  let cp:=fun h=>SourceRigidResidual.mean (b h)
  let Vc:=fun h=>commonLower q L n j strength (μ h)
  let Vnth:=fun h t x=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ h k i t) n x
  let Vu:=fun h=>upper q L N n strength (μ h)
  let F:=fun V:Fin 2→ℝ→Plane→Plane=>fun h (z:Plane)=>
    (Scales.tau q L n/d) • (V h t (cp h+d • z)-V h t (cp h))
  let Vp:=fun h i=>HierarchyVelocitySplitting.nonself q L N j i strength (fun k l=>μ h k l t)
  let remote:=fun h=>HierarchyExteriorFiniteGradient.field q L N j strength (fun k l=>μ h k l t)
  let point:=fun h i=>∑l∈Finset.univ.erase i,(Scales.Gamma q L j*strength l) • kernel (b h i-b h l)
  let r:=fun h i=>(∫x:Plane,μ h j i t x • Vp h i x)-(remote h (b h i)+point h i)
  let eObs:=fun h i=>(Scales.tau q L n/d) • r h i
  let patchGroup:=fun E:Fin 2→Configuration=>
    ‖HierarchySourceShapeResidualC1.patch (p 1) (E 1)-HierarchySourceShapeResidualC1.patch (p 0) (E 0)‖+
    |HierarchySourcePhaseResidualC1.patch (p 1) (E 1)-HierarchySourcePhaseResidualC1.patch (p 0) (E 0)|+
    ‖SourceOffsetProjection.Loff (E 1-E 0)‖
  let B:=rho*K*‖actualDelta‖+group (F Vc)+group (F Vnth)+group (F Vu)+patchGroup eObs
  (path 1 sObs-path 0 sObs)=actualDelta ∧
  (∀h,yc h=inverseConfiguration (p h)) ∧ ‖rho • fullRhs‖≤B ∧
  HasDerivAt (fun z=>path 1 z-path 0 z) (rho • fullRhs) sObs ∧
  ‖deriv (fun z=>path 1 z-path 0 z) sObs‖≤B ∧
  ∀ε>0,∀ᶠ h:ℝ in 𝓝[>] 0,
    (‖path 1 (sObs+h)-path 0 (sObs+h)‖-‖path 1 sObs-path 0 sObs‖)/h<B+ε

private theorem observed_physical_slope_at
    {q L δ T t tinObs sObs Cphase Cres Cquad Clinear Cscaled Cevt rQuiet CpatchQ Ccentral CqShape CqPhase:ℝ}
    (hStatic:CoarseFullRhsNormCapability Ccentral CqShape CqPhase)
    {κ Λ R M C τStar:ℝ}
    {n N:ℕ} (j:Fin n) (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (ht:t∈Ioo (0:ℝ) T) (hObs:time tinObs (Scales.tau q L n) sObs=t)
    (Φ:Fin 2→ℝ→ℝ)
    (hGiven:GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j)
      Cphase Cres Cquad Clinear Cscaled Cevt rQuiet CpatchQ j N Ω μ Φ)
    (hPhase:ObservedPhaseData q L T t tinObs sObs Clinear Cquad Cres j n N Ω μ Φ)
    (hFull:ObservedFullData q L t tinObs sObs j n N Ω μ Φ)
    (hParam:∀h,(actualParameters q L (μ h) j (Φ h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) j (Φ h) t).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
        inverseTuple (actualParameters q L (μ h) j (Φ h) t))
    (G:Fin 4→Fin 2→ℝ→WeightedWienerSpace.Space ℤ)
    (hClock:t/Scales.tau q L j≤τStar)
    (hPoint:PointRemainderData q L T κ Λ R M C (1/2) τStar (fun _=>N) strength μ j G) :
    SelectedObservedCoarseSlopeHelper.ObservedSlopeData q L t tinObs sObs Ccentral CqShape CqPhase Clinear j n N Ω μ Φ ∧
    ObservedPhysicalSlopeData q L t tinObs sObs Ccentral CqShape CqPhase Clinear j n N Ω μ Φ:=by
  have hAll:=SelectedObservedCoarseSlopeHelper.observed_coarse_slope_at hStatic j Ω μ ht hObs Φ hGiven hPhase hFull hParam
  have hOld:=hAll.2.2.2.2
  refine ⟨hOld,?_⟩
  dsimp only [ObservedPhysicalSlopeData]
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let u:=t/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h j)
  let un:=fun h=>velocity 0 τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h s i=>centers (ν h) i s
  let γ:=fun h s=>CenteredChart.axesCLM (y h s)
  let Θ:=fun h s=>Φ h (time 0 τ s)
  let p:Fin 2→Parameters:=fun h=>
    ((Intrinsic.A (γ h u).1.1 (γ h u).1.2,ActualSaddle.U (γ h u).1.1 (γ h u).1.2,
      ActualSaddle.V (γ h u).1.1 (γ h u).1.2),(Θ h u,(γ h u).2))
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let yc:=fun h i=>y h u i-m h
  let Hc:=fun h=>centered 0 τ d (commonLower q L n j strength (μ h)) u (m h)
  let Hn:=fun h=>if j<n then centered 0 τ d
    (fun t x=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ h k i t) n x) u (m h) else 0
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) u (m h)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let Q:Fin 2→SourceShapeProjection.Shape:=fun h=>
    (0,coordinateRate (p h).1*(p h).1.2.1,-coordinateRate (p h).1*(p h).1.2.2)+
      SourceQuadraticShapeDifference.coordinateError (p h)+
      SourceShapeProjection.projected (p h) (Hc h)+SourceShapeProjection.projected (p h) (Hn h)+
      SourceShapeProjection.projected (p h) (Hu h)+HierarchySourceShapeResidualC1.patch (p h) (e h)
  let Xr:=fun h=>SourceOffsetProjection.projected (yc h) (Hc h)+
    SourceOffsetProjection.projected (yc h) (Hn h)+SourceOffsetProjection.projected (yc h) (Hu h)+
    SourceOffsetProjection.Loff (e h)
  let phaseResidual:=(SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0))+
    (SourcePhaseProjection.projected (p 1) (Hc 1)-SourcePhaseProjection.projected (p 0) (Hc 0))+
    (SourcePhaseProjection.projected (p 1) (Hn 1)-SourcePhaseProjection.projected (p 0) (Hn 0))+
    (SourcePhaseProjection.projected (p 1) (Hu 1)-SourcePhaseProjection.projected (p 0) (Hu 0))+
    (HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0))
  let phaseColumns:=SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1*((p 1).1.1-(p 0).1.1)+
    SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1*((p 1).1.2.1-(p 0).1.2.1)+
    SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1*((p 1).1.2.2-(p 0).1.2.2)
  let phaseRate:=phaseColumns+phaseResidual
  let rho:=Scales.tau q L n/τ
  let fullRhs:Parameters:=(Q 1-Q 0,(phaseRate,Xr 1-Xr 0))
  let path:=fun h z=>actualParameters q L (μ h) j (Φ h) (time tinObs (Scales.tau q L n) z)
  let group:=fun H:Fin 2→Plane→Plane=>
    ‖SourceShapeProjection.projected (p 1) (H 1)-SourceShapeProjection.projected (p 0) (H 0)‖+
    |SourcePhaseProjection.projected (p 1) (H 1)-SourcePhaseProjection.projected (p 0) (H 0)|+
    ‖SourceOffsetProjection.projected (yc 1) (H 1)-SourceOffsetProjection.projected (yc 0) (H 0)‖
  let K:=Ccentral+3*Clinear+(33/256)*(CqShape+CqPhase)
  let actualDelta:=actualParameters q L (μ 1) j (Φ 1) t-actualParameters q L (μ 0) j (Φ 0) t
  let b:=fun h i=>center (μ h j i t)
  let cp:=fun h=>SourceRigidResidual.mean (b h)
  let Vc:=fun h=>commonLower q L n j strength (μ h)
  let Vnth:=fun h t x=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ h k i t) n x
  let Vu:=fun h=>upper q L N n strength (μ h)
  let F:=fun V:Fin 2→ℝ→Plane→Plane=>fun h (z:Plane)=>
    (Scales.tau q L n/d) • (V h t (cp h+d • z)-V h t (cp h))
  let Vp:=fun h i=>HierarchyVelocitySplitting.nonself q L N j i strength (fun k l=>μ h k l t)
  let remote:=fun h=>HierarchyExteriorFiniteGradient.field q L N j strength (fun k l=>μ h k l t)
  let point:=fun h i=>∑l∈Finset.univ.erase i,(Scales.Gamma q L j*strength l) • kernel (b h i-b h l)
  let r:=fun h i=>(∫x:Plane,μ h j i t x • Vp h i x)-(remote h (b h i)+point h i)
  let eObs:=fun h i=>(Scales.tau q L n/d) • r h i
  let patchGroup:=fun E:Fin 2→Configuration=>
    ‖HierarchySourceShapeResidualC1.patch (p 1) (E 1)-HierarchySourceShapeResidualC1.patch (p 0) (E 0)‖+
    |HierarchySourcePhaseResidualC1.patch (p 1) (E 1)-HierarchySourcePhaseResidualC1.patch (p 0) (E 0)|+
    ‖SourceOffsetProjection.Loff (E 1-E 0)‖
  let B:=rho*K*‖actualDelta‖+group (F Vc)+group (F Vnth)+group (F Vu)+patchGroup eObs
  let Bnative:=K*‖actualDelta‖+group Hc+group Hn+group Hu+
    ‖HierarchySourceShapeResidualC1.patch (p 1) (e 1)-HierarchySourceShapeResidualC1.patch (p 0) (e 0)‖+
    |HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0)|+
    ‖SourceOffsetProjection.Loff (e 1-e 0)‖
  have hτ:0<τ:=Scales.tau_pos q L j
  have hτn:0<Scales.tau q L n:=Scales.tau_pos q L n
  have hd:0<d:=Scales.d_pos q L j
  have hRho:0≤rho:=(div_pos hτn hτ).le
  have hTime:time 0 τ u=t:=by rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hTimeLiteral:time 0 (Scales.tau q L j) (t/Scales.tau q L j)=t:=hTime
  have hMean (h:Fin 2):m h=SourceRigidResidual.mean (fun i=>center (density d 1 (μ h j i t))):=by
    dsimp only [m,y,ν,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers]
    rw [hTimeLiteral]
    rfl
  have hGroup (V:Fin 2→ℝ→Plane→Plane):
      rho*group (fun h=>centered 0 τ d (V h) u (m h))=group (F V):=by
    have hh:=SelectedObservedProjectionGroupClockHelper.paired_group_clock hd hτ hτn.le
      (fun h i=>μ h j i t) (fun h i=>(hAll.1 h i).1) V t p yc
    simpa only [hMean] using hh.2.2.2.2.2
  have hGc:rho*group Hc=group (F Vc):=hGroup Vc
  have hGn:rho*group Hn=group (F Vnth):=by
    simpa only [Hn,if_pos j.isLt] using hGroup Vnth
  have hGu:rho*group Hu=group (F Vu):=hGroup Vu
  have hGp:rho*patchGroup e=patchGroup eObs:=by
    exact native_patch_group_clock_at (fun _=>N) Ω μ G ht hClock hτn hFull.1 hPoint p
  have hRegroup:Bnative=K*‖actualDelta‖+group Hc+group Hn+group Hu+patchGroup e:=by
    dsimp only [Bnative,patchGroup]
    ring
  have hBudget:rho*Bnative=B:=by
    dsimp only [B]
    rw [hRegroup,mul_add,mul_add,mul_add,mul_add,hGc,hGn,hGu,hGp]
    ring
  have hRaw:‖fullRhs‖≤Bnative:=hOld.2.2.1
  have hDeriv:‖deriv (fun z=>path 1 z-path 0 z) sObs‖≤rho*Bnative:=hOld.2.2.2.2.1
  refine ⟨hOld.1,hOld.2.1,?_,hOld.2.2.2.1,hDeriv.trans_eq hBudget,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg hRho]
    exact (mul_le_mul_of_nonneg_left hRaw hRho).trans_eq hBudget
  · intro ε hε
    have hh:∀ᶠ h:ℝ in 𝓝[>] 0,
        (‖path 1 (sObs+h)-path 0 (sObs+h)‖-‖path 1 sObs-path 0 sObs‖)/h<rho*Bnative+ε:=hOld.2.2.2.2.2 ε hε
    filter_upwards [hh] with h hh
    simpa only [hBudget] using hh

end EulerLean.Patch.HierarchyQuietSelectedCoarseSlopeC1

namespace EulerLean.Patch.SelectedUpperMeanBallGradientHelper
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex ConfigurationField
open KernelGradient KernelSecondOperator CanonicalSpatialRescaling
open scoped Topology ENNReal

private theorem upper_on_mean_ball {q L δ:ℝ} (hL:Real.log 8≤L)
    (hδ:0≤δ) (hδmax:δ≤1/64) {n:ℕ} (k:Fin n)
    {N:Fin 2→ℕ} (hnN:∀h,n≤N h)
    {H:Fin 2→ℝ} {Ω:Fin 2→ℝ→Plane→ℝ} {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h)
      (fun s=>canonicalVelocity (Ω h s)) (X h) (Y h))
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h m,m≤N h→∀i,Flow.ExactTransportOn (H h) (μ h m i) (μ₀ h m i) (X h))
    (h1:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) 1 volume)
    (hTop:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) ⊤ volume)
    (hpos:∀h m,m≤N h→∀i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ h m i y)
    (hmass:∀h m,m≤N h→∀i,(∫y:Plane,μ₀ h m i y)=1)
    (t:ℝ) (ht:∀h,t∈Icc (0:ℝ) (H h)) (Z:Fin 2→Plane)
    (hcarrier:∀h m,m≤N h→∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)→μ h m i t y=0)
    (hBall:2*Scales.d q L k≤δ*Scales.R L k):
    let b:=fun h m i=>center (μ h m i t)
    let c:=fun h m=>SourceRigidResidual.mean (b h m)
    let ω:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (fun i=>μ h j i t)
    let I:=fun h j=>∫y:Plane,ω h j y • y
    let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
      ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
      ∑i:Fin 4,variance (μ h j i t)
    let J:=fun h=>Finset.Ico (n+1) (N h+1)
    let U:=fun h=>HierarchyNormalizedRemoteSplit.upper q L (N h) n strength (μ h) t
    let M:=fun h r=>16*(Scales.tau q L n/(Scales.R L r)^3)*(∑j∈J h,‖I h j‖)+
      96*(Scales.tau q L n/(Scales.R L r)^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
    (∀h m,m≤N h→∀i,MemLp (μ h m i t) 1 volume ∧ MemLp (μ h m i t) ⊤ volume ∧
      (∀ᵐy∂(volume:Measure Plane),0≤μ h m i t y) ∧ (∫y:Plane,μ h m i t y)=1 ∧
      Integrable (fun y:Plane=>μ h m i t y • y) volume ∧
      Integrable (fun y:Plane=>density (Scales.d q L m) 1 (μ h m i t) y • y) volume ∧
      center (density (Scales.d q L m) 1 (μ h m i t))=(Scales.d q L m)⁻¹ • b h m i ∧
      b h m i∈Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)) ∧
    (∀h m,m≤N h→∀i,Integrable (fun y:Plane=>μ h m i t y*‖y-b h m i‖^2) volume ∧
      0≤variance (μ h m i t)) ∧
    (∀h m,m≤N h→c h m∈Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)) ∧
    (∀h j,j∈J h→0≤B h j) ∧
    (∀h,M h k≤M h n) ∧ ∀z:Plane,‖z‖≤2→
      (∀h,c h k+Scales.d q L k • z∈
        Metric.closedBall (Z h+(Scales.R L k:Plane)) (2*δ*Scales.R L k)) ∧
      (∀h j,j∈J h→Integrable (ω h j) volume ∧
        Integrable (fun y:Plane=>ω h j y • y) volume ∧
        Integrable (fun y:Plane=>ω h j y • kernel (c h k+Scales.d q L k • z-y)) volume ∧
        Integrable (fun y:Plane=>ω h j y • gradient (c h k+Scales.d q L k • z-y)) volume ∧
        (∫y:Plane,ω h j y)=0 ∧ I h j=∑i:Fin 4,(Scales.Gamma q L j*strength i) • b h j i) ∧
      (∀h,HasFDerivAt (U h)
        (∑j∈J h,∫y:Plane,ω h j y • gradient (c h k+Scales.d q L k • z-y))
        (c h k+Scales.d q L k • z) ∧
        Scales.tau q L n*‖fderiv ℝ (U h) (c h k+Scales.d q L k • z)‖≤M h k) ∧
      Scales.tau q L n*‖fderiv ℝ (U 0) (c 0 k+Scales.d q L k • z)-
        fderiv ℝ (U 1) (c 1 k+Scales.d q L k • z)‖≤M 0 k+M 1 k ∧
      M 0 k+M 1 k≤M 0 n+M 1 n:=by
  dsimp only
  classical
  let b:=fun h m i=>center (μ h m i t)
  let c:=fun h m=>SourceRigidResidual.mean (b h m)
  let ω:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (fun i=>μ h j i t)
  let I:=fun h j=>∫y:Plane,ω h j y • y
  let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
    ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
    ∑i:Fin 4,variance (μ h j i t)
  let J:=fun h=>Finset.Ico (n+1) (N h+1)
  let U:=fun h=>HierarchyNormalizedRemoteSplit.upper q L (N h) n strength (μ h) t
  let M:=fun h r=>16*(Scales.tau q L n/(Scales.R L r)^3)*(∑j∈J h,‖I h j‖)+
    96*(Scales.tau q L n/(Scales.R L r)^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
  have hBase (h:Fin 2):=HierarchyUpperTailCentroidAverage.bound (q:=q) hL hδ hδmax k.isLt (hnN h)
    (hflow h) (μ h) (μ₀ h) (htr h) (h1 h) (hTop h) (hpos h) (hmass h) t (ht h) (Z h) (hcarrier h)
  have hMom:=fun h=> (hBase h).1
  have hVar:=fun h=> (hBase h).2.1
  have hB (h:Fin 2) (j:ℕ) (hj:j∈J h):0≤B h j:=(hBase h).2.2.1 j hj
  have hMean (h:Fin 2) (m:ℕ) (hm:m≤N h):
      c h m∈Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m):=
    NeutralClusterVelocityTaylor.mean_mem_closedBall (b h m) (fun i=>(hMom h m hm i).2.2.2.2.2.2.2)
  have hR:Scales.R L n≤Scales.R L k:=
    StoppedHierarchySeparation.radius_antitone (Scales.L_pos_of_log_eight_le hL).le k.isLt.le
  have hMono (h:Fin 2):M h k≤M h n:=by
    have hSI:0≤∑j∈J h,‖I h j‖:=Finset.sum_nonneg fun j _=>norm_nonneg _
    have hSB:0≤∑j∈J h,Scales.Gamma q L j*B h j:=
      Finset.sum_nonneg fun j hj=>mul_nonneg (Scales.Gamma_pos q L j).le (hB h j hj)
    have hDiv (p:ℕ):Scales.tau q L n/(Scales.R L k)^p≤Scales.tau q L n/(Scales.R L n)^p:=
      div_le_div_of_nonneg_left (Scales.tau_pos q L n).le (pow_pos (Scales.R_pos L n) p)
        (pow_le_pow_left₀ (Scales.R_pos L n).le hR p)
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hDiv 3) (by norm_num)) hSI)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hDiv 4) (by norm_num)) hSB)
  refine ⟨hMom,hVar,hMean,hB,hMono,?_⟩
  intro z hz
  let x:=fun h=>c h k+Scales.d q L k • z
  have hkN (h:Fin 2):(k:ℕ)≤N h:=k.isLt.le.trans (hnN h)
  have hx (h:Fin 2):x h∈Metric.closedBall
      (Z h+(Scales.R L k:Plane)) (2*δ*Scales.R L k):=by
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    calc
      _≤‖c h k-(Z h+(Scales.R L k:Plane))‖+‖Scales.d q L k • z‖:=by
        dsimp only [x]
        rw [add_sub_right_comm]
        exact norm_add_le _ _
      _≤δ*Scales.R L k+Scales.d q L k*2:=add_le_add
        (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hMean h k (hkN h))
        (by rw [norm_smul,Real.norm_of_nonneg (Scales.d_pos q L k).le]
            exact mul_le_mul_of_nonneg_left hz (Scales.d_pos q L k).le)
      _≤δ*Scales.R L k+δ*Scales.R L k:=add_le_add le_rfl
        ((mul_comm (Scales.d q L k) 2).le.trans hBall)
      _=2*δ*Scales.R L k:=by ring
  have hAll (h:Fin 2):=HierarchyUpperNeutralNormalizedC1.bounds (q:=q) hL hδ hδmax k.isLt.le
    (hflow h) (μ h) (μ₀ h) (htr h) (h1 h) (hTop h) (hpos h) (hmass h)
    t (ht h) (Z h) (x h) (hcarrier h) (hx h)
  have hD (h:Fin 2):HasFDerivAt (U h)
      (∑j∈J h,∫y:Plane,ω h j y • gradient (x h-y)) (x h):=
    (hAll h).1.2.2.2.2.2.2.2.2.2.1
  have hSharp (h:Fin 2):Scales.tau q L n*‖fderiv ℝ (U h) (x h)‖≤M h k:=by
    have hGrad:‖fderiv ℝ (U h) (x h)‖≤
        ∑j∈J h,(2*‖I h j‖/(Scales.R L k/2)^3+
          6*Scales.Gamma q L j*B h j/(Scales.R L k/2)^4):=
      (hAll h).1.2.2.2.2.2.2.2.2.2.2.2.1
    have hSum:(∑j∈J h,(2*‖I h j‖/(Scales.R L k/2)^3+
        6*Scales.Gamma q L j*B h j/(Scales.R L k/2)^4))=
        2*(∑j∈J h,‖I h j‖)/(Scales.R L k/2)^3+
        6*(∑j∈J h,Scales.Gamma q L j*B h j)/(Scales.R L k/2)^4:=by
      simp only [Finset.sum_add_distrib,Finset.sum_div,Finset.mul_sum,mul_assoc]
    rw [hSum] at hGrad
    apply (mul_le_mul_of_nonneg_left hGrad (Scales.tau_pos q L n).le).trans_eq
    dsimp only [M]
    field_simp [(Scales.R_pos L k).ne']
    ring
  have hRows (h:Fin 2) (j:ℕ) (hj:j∈J h):=
    (hAll h).1.1 j hj
  refine ⟨hx,fun h j hj=>⟨(hRows h j hj).1,(hRows h j hj).2.1,
    (hRows h j hj).2.2.1,(hRows h j hj).2.2.2.1,
    (hRows h j hj).2.2.2.2.2.1,(hRows h j hj).2.2.2.2.2.2⟩,
    fun h=>⟨hD h,hSharp h⟩,?_,add_le_add (hMono 0) (hMono 1)⟩
  calc
    _≤Scales.tau q L n*(‖fderiv ℝ (U 0) (x 0)‖+‖fderiv ℝ (U 1) (x 1)‖):=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Scales.tau_pos q L n).le
    _=Scales.tau q L n*‖fderiv ℝ (U 0) (x 0)‖+
        Scales.tau q L n*‖fderiv ℝ (U 1) (x 1)‖:=mul_add _ _ _
    _≤M 0 k+M 1 k:=add_le_add (hSharp 0) (hSharp 1)

end EulerLean.Patch.SelectedUpperMeanBallGradientHelper

namespace EulerLean.Patch.SelectedUpperMeanBallGradientHelper
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex ConfigurationField
open KernelGradient CanonicalSpatialRescaling
open scoped Topology ENNReal

private theorem upper_absolute_at_point {q L δ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    {k n N:ℕ} (hkn:k<n) (hnN:n≤N) (μ:ℕ→Fin 4→Plane→ℝ) (Z x:Plane)
    (hμ:∀j≤N,∀i,Integrable (μ j i) volume)
    (hpos:∀j≤N,∀i,∀ᵐy∂(volume:Measure Plane),0≤μ j i y)
    (hmass:∀j≤N,∀i,(∫y:Plane,μ j i y)=1)
    (hcarrier:∀j≤N,∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i y=0)
    (hx:x∈Metric.closedBall (Z+(Scales.R L k:Plane)) (2*δ*Scales.R L k)):
    let J:=Finset.Ico (n+1) (N+1)
    let U:=fun y:Plane=>∑j∈J,HierarchyVelocitySplitting.configuration q L strength μ j y
    (∀j∈J,∀i,Integrable (fun y:Plane=>μ j i y • kernel (x-y)) volume ∧
      Integrable (fun y:Plane=>μ j i y • gradient (x-y)) volume) ∧
    HasFDerivAt U (∑j∈J,∑i:Fin 4,(Scales.Gamma q L j*strength i) •
      (∫y:Plane,μ j i y • gradient (x-y))) x ∧
    ‖fderiv ℝ U x‖≤64*Scales.h L^Scales.beta q:=by
  dsimp only
  classical
  let J:=Finset.Ico (n+1) (N+1)
  have hjN (j:ℕ) (hj:j∈J):j≤N:=Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2
  have hkj (j:ℕ) (hj:j∈J):k≠j:=by have hh:=(Finset.mem_Ico.mp hj).1;omega
  have hSource (j:ℕ) (hj:j∈J) (i:Fin 4):=HierarchyExteriorGradient.source_gradient_bound hL hδ hδmax
    (hkj j hj) Z x (hμ j (hjN j hj) i) (hpos j (hjN j hj) i) (hmass j (hjN j hj) i)
    hx (hcarrier j (hjN j hj) i)
  have hD:=HasFDerivAt.sum (fun j hj=>HasFDerivAt.sum (fun i (_:i∈Finset.univ)=>
    (hSource j hj i).2.2.1.const_smul (Scales.Gamma q L j*strength i)))
  have hDF:HasFDerivAt
      (fun y:Plane=>∑j∈J,HierarchyVelocitySplitting.configuration q L strength μ j y)
      (∑j∈J,∑i:Fin 4,(Scales.Gamma q L j*strength i) •
        (∫y:Plane,μ j i y • gradient (x-y))) x:=by
    have he:(fun y:Plane=>∑j∈J,HierarchyVelocitySplitting.configuration q L strength μ j y)=
        ∑j∈J,∑i:Fin 4,(Scales.Gamma q L j*strength i) • canonicalVelocity (μ j i):=by
      funext y
      simp only [HierarchyVelocitySplitting.configuration,Finset.sum_apply,Pi.smul_apply]
    rw [he]
    exact hD
  have hSubset:J⊆(Finset.range (N+1)).erase k:=by
    intro j hj
    exact Finset.mem_erase.mpr ⟨(hkj j hj).symm,Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2⟩
  have hMass:(∑j∈J,Scales.Gamma q L j/(max (Scales.R L k) (Scales.R L j))^2)≤
      4*Scales.h L^Scales.beta q:=
    (Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun j _ _=>
      div_nonneg (Scales.Gamma_pos q L j).le (sq_nonneg _))).trans
        (HierarchyExteriorFiniteGradient.other_index_mass_sum_le hq hL hScale (hkn.le.trans hnN))
  have hTerm (j:ℕ) (hj:j∈J) (i:Fin 4):
      ‖(Scales.Gamma q L j*strength i) • (∫y:Plane,μ j i y • gradient (x-y))‖≤
        Scales.Gamma q L j*(4/(max (Scales.R L k) (Scales.R L j))^2):=by
    have hs:|strength i|=1:=by fin_cases i <;> norm_num [strength]
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (Scales.Gamma_pos q L j),hs,mul_one]
    apply mul_le_mul_of_nonneg_left _ (Scales.Gamma_pos q L j).le
    rw [←(hSource j hj i).2.2.1.fderiv]
    exact (hSource j hj i).2.2.2
  refine ⟨fun j hj i=>⟨(hSource j hj i).1,(hSource j hj i).2.1⟩,hDF,?_⟩
  rw [hDF.fderiv]
  calc
    _≤∑j∈J,‖∑i:Fin 4,(Scales.Gamma q L j*strength i) •
        (∫y:Plane,μ j i y • gradient (x-y))‖:=norm_sum_le _ _
    _≤∑j∈J,∑i:Fin 4,‖(Scales.Gamma q L j*strength i) •
        (∫y:Plane,μ j i y • gradient (x-y))‖:=Finset.sum_le_sum fun j _=>norm_sum_le _ _
    _≤∑j∈J,∑_i:Fin 4,Scales.Gamma q L j*(4/(max (Scales.R L k) (Scales.R L j))^2):=
      Finset.sum_le_sum fun j hj=>Finset.sum_le_sum fun i _=>hTerm j hj i
    _=16*∑j∈J,Scales.Gamma q L j/(max (Scales.R L k) (Scales.R L j))^2:=by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _≤16*(4*Scales.h L^Scales.beta q):=mul_le_mul_of_nonneg_left hMass (by norm_num)
    _=64*Scales.h L^Scales.beta q:=by ring

private theorem normalized_upper_on_mean_ball {q L δ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:0≤δ) (hδmax:δ≤1/64) {n:ℕ} (k:Fin n)
    {N:Fin 2→ℕ} (hnN:∀h,n≤N h)
    {H:Fin 2→ℝ} {Ω:Fin 2→ℝ→Plane→ℝ} {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h)
      (fun s=>canonicalVelocity (Ω h s)) (X h) (Y h))
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h m,m≤N h→∀i,Flow.ExactTransportOn (H h) (μ h m i) (μ₀ h m i) (X h))
    (h1:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) 1 volume)
    (hTop:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) ⊤ volume)
    (hpos:∀h m,m≤N h→∀i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ h m i y)
    (hmass:∀h m,m≤N h→∀i,(∫y:Plane,μ₀ h m i y)=1)
    (t:ℝ) (ht:∀h,t∈Icc (0:ℝ) (H h)) (Z:Fin 2→Plane)
    (hcarrier:∀h m,m≤N h→∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)→μ h m i t y=0)
    (hBall:2*Scales.d q L k≤δ*Scales.R L k):
    (
    let b:=fun h m i=>center (μ h m i t)
    let c:=fun h m=>SourceRigidResidual.mean (b h m)
    let ω:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (fun i=>μ h j i t)
    let I:=fun h j=>∫y:Plane,ω h j y • y
    let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
      ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
      ∑i:Fin 4,variance (μ h j i t)
    let J:=fun h=>Finset.Ico (n+1) (N h+1)
    let U:=fun h=>HierarchyNormalizedRemoteSplit.upper q L (N h) n strength (μ h) t
    let M:=fun h r=>16*(Scales.tau q L n/(Scales.R L r)^3)*(∑j∈J h,‖I h j‖)+
      96*(Scales.tau q L n/(Scales.R L r)^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
    (∀h m,m≤N h→∀i,MemLp (μ h m i t) 1 volume ∧ MemLp (μ h m i t) ⊤ volume ∧
      (∀ᵐy∂(volume:Measure Plane),0≤μ h m i t y) ∧ (∫y:Plane,μ h m i t y)=1 ∧
      Integrable (fun y:Plane=>μ h m i t y • y) volume ∧
      Integrable (fun y:Plane=>density (Scales.d q L m) 1 (μ h m i t) y • y) volume ∧
      center (density (Scales.d q L m) 1 (μ h m i t))=(Scales.d q L m)⁻¹ • b h m i ∧
      b h m i∈Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)) ∧
    (∀h m,m≤N h→∀i,Integrable (fun y:Plane=>μ h m i t y*‖y-b h m i‖^2) volume ∧
      0≤variance (μ h m i t)) ∧
    (∀h m,m≤N h→c h m∈Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)) ∧
    (∀h j,j∈J h→0≤B h j) ∧
    (∀h,M h k≤M h n) ∧ ∀z:Plane,‖z‖≤2→
      (∀h,c h k+Scales.d q L k • z∈
        Metric.closedBall (Z h+(Scales.R L k:Plane)) (2*δ*Scales.R L k)) ∧
      (∀h j,j∈J h→Integrable (ω h j) volume ∧
        Integrable (fun y:Plane=>ω h j y • y) volume ∧
        Integrable (fun y:Plane=>ω h j y • kernel (c h k+Scales.d q L k • z-y)) volume ∧
        Integrable (fun y:Plane=>ω h j y • gradient (c h k+Scales.d q L k • z-y)) volume ∧
        (∫y:Plane,ω h j y)=0 ∧ I h j=∑i:Fin 4,(Scales.Gamma q L j*strength i) • b h j i) ∧
      (∀h,HasFDerivAt (U h)
        (∑j∈J h,∫y:Plane,ω h j y • gradient (c h k+Scales.d q L k • z-y))
        (c h k+Scales.d q L k • z) ∧
        Scales.tau q L n*‖fderiv ℝ (U h) (c h k+Scales.d q L k • z)‖≤M h k) ∧
      Scales.tau q L n*‖fderiv ℝ (U 0) (c 0 k+Scales.d q L k • z)-
        fderiv ℝ (U 1) (c 1 k+Scales.d q L k • z)‖≤M 0 k+M 1 k ∧
      M 0 k+M 1 k≤M 0 n+M 1 n) ∧
    (let b:=fun h m i=>center (μ h m i t)
      let c:=fun h m=>SourceRigidResidual.mean (b h m)
      let U:=fun h=>HierarchyNormalizedRemoteSplit.upper q L (N h) n strength (μ h) t
      let F:=fun h (z:Plane)=>(Scales.tau q L n/Scales.d q L k) •
        (U h (c h k+Scales.d q L k • z)-U h (c h k))
      let ω:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (fun i=>μ h j i t)
      let I:=fun h j=>∫y:Plane,ω h j y • y
      let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
        ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
        ∑i:Fin 4,variance (μ h j i t)
      let J:=fun h=>Finset.Ico (n+1) (N h+1)
      let M:=fun h r=>16*(Scales.tau q L n/(Scales.R L r)^3)*(∑j∈J h,‖I h j‖)+
        96*(Scales.tau q L n/(Scales.R L r)^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
      (∀h,F h 0=0) ∧ ∀z:Plane,‖z‖≤2→
        (∀h,HasFDerivAt (F h)
          (Scales.tau q L n • fderiv ℝ (U h) (c h k+Scales.d q L k • z)) z ∧
          ‖fderiv ℝ (F h) z‖≤64*(Scales.tau q L n*Scales.h L^Scales.beta q)) ∧
        HasFDerivAt (fun w=>F 0 w-F 1 w)
          (Scales.tau q L n • (fderiv ℝ (U 0) (c 0 k+Scales.d q L k • z)-
            fderiv ℝ (U 1) (c 1 k+Scales.d q L k • z))) z ∧
        ‖fderiv ℝ (fun w=>F 0 w-F 1 w) z‖≤M 0 k+M 1 k ∧
        M 0 k+M 1 k≤M 0 n+M 1 n):=by
  have hRaw:=upper_on_mean_ball hL hδ hδmax k hnN hflow μ μ₀ htr h1 hTop hpos hmass
    t ht Z hcarrier hBall
  refine ⟨hRaw,?_⟩
  dsimp only
  let b:=fun h m i=>center (μ h m i t)
  let c:=fun h m=>SourceRigidResidual.mean (b h m)
  let U:=fun h=>HierarchyNormalizedRemoteSplit.upper q L (N h) n strength (μ h) t
  let F:=fun h (z:Plane)=>(Scales.tau q L n/Scales.d q L k) •
    (U h (c h k+Scales.d q L k • z)-U h (c h k))
  have hd:=Scales.d_pos q L k
  have hτ:=Scales.tau_pos q L n
  refine ⟨?_,?_⟩
  · intro h
    simp only [smul_zero,add_zero,sub_self]
  · intro z hz
    have hPoint:=hRaw.2.2.2.2.2 z hz
    have hAbs (h:Fin 2):=upper_absolute_at_point hq hL hScale hδ hδmax k.isLt (hnN h)
      (fun m i=>μ h m i t) (Z h) (c h k+Scales.d q L k • z)
      (fun m hm i=>memLp_one_iff_integrable.mp (hRaw.1 h m hm i).1)
      (fun m hm i=>(hRaw.1 h m hm i).2.2.1)
      (fun m hm i=>(hRaw.1 h m hm i).2.2.2.1)
      (hcarrier h) (hPoint.1 h)
    have hFJet (h:Fin 2):HasFDerivAt (F h)
        (Scales.tau q L n • fderiv ℝ (U h) (c h k+Scales.d q L k • z)) z:=by
      have hUD:HasFDerivAt (U h) (fderiv ℝ (U h) (c h k+Scales.d q L k • z))
          (c h k+Scales.d q L k • z):=((hPoint.2.2.1 h).1.differentiableAt).hasFDerivAt
      have hAffine:HasFDerivAt (fun w:Plane=>c h k+Scales.d q L k • w)
          (Scales.d q L k • ContinuousLinearMap.id ℝ Plane) z:=
        ((ContinuousLinearMap.id ℝ Plane).hasFDerivAt.const_smul (Scales.d q L k)).const_add _
      have hh:=((hUD.comp z hAffine).sub_const (U h (c h k))).const_smul
        (Scales.tau q L n/Scales.d q L k)
      convert! hh using 1
      ext v
      simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
        map_smul,smul_smul,div_mul_cancel₀ _ hd.ne']
    have hDiff:=((hFJet 0).sub (hFJet 1))
    rw [←smul_sub] at hDiff
    refine ⟨?_,hDiff,?_,hPoint.2.2.2.2⟩
    · intro h
      refine ⟨hFJet h,?_⟩
      change ‖fderiv ℝ (F h) z‖≤_
      rw [(hFJet h).fderiv,norm_smul,Real.norm_of_nonneg hτ.le]
      exact (mul_le_mul_of_nonneg_left (hAbs h).2.2 hτ.le).trans_eq (by ring)
    · change ‖fderiv ℝ (F 0-F 1) z‖≤_
      rw [hDiff.fderiv,norm_smul,Real.norm_of_nonneg hτ.le]
      exact hPoint.2.2.2.1

end EulerLean.Patch.SelectedUpperMeanBallGradientHelper

namespace EulerLean.Patch.SelectedUpperMeanBallGradientHelper
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex FullChartSmooth
open CanonicalSpatialRescaling HierarchyAlignedPositions HierarchyQuietSelectedLowerCoordinateC1
open WeightedWienerSpace CircularMultiplier
open scoped Topology ENNReal

private def NthStaticBounds (Cs Cp Cc:ℝ):Prop:=
  (∀(p q:Parameters)(H K:Plane→Plane)(M D:ℝ),
    p.1∈smallSaddleBox→q.1∈smallSaddleBox→‖p.2.2‖≤1/16→‖q.2.2‖≤1/16→
    (∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ H x)→
    (∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ H x‖≤M)→
    (∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ (H-K) x)→
    (∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ (H-K) x‖≤D)→
    ‖SourceShapeProjection.projected p H-SourceShapeProjection.projected q K‖≤Cs*(M*‖p-q‖+D)) ∧
  (∀(p q:Parameters)(H K:Plane→Plane)(M D:ℝ),
    p.1∈smallSaddleBox→q.1∈smallSaddleBox→‖p.2.2‖≤1/16→‖q.2.2‖≤1/16→
    (∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ H x)→
    (∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ H x‖≤M)→
    (∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ (H-K) x)→
    (∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ (H-K) x‖≤D)→
    |SourcePhaseProjection.projected p H-SourcePhaseProjection.projected q K|≤Cp*(M*‖p-q‖+D)) ∧
  (∀ p q : Parameters,
    p.1 ∈ smallSaddleBox → q.1 ∈ smallSaddleBox →
    ‖p.2.2‖ ≤ 1/16 → ‖q.2.2‖ ≤ 1/16 →
    ‖inverseConfiguration p-inverseConfiguration q‖ ≤ Cc*‖p-q‖)

private theorem projection_group_bound {Cs Cp Cc M D:ℝ}
    (hStatic:NthStaticBounds Cs Cp Cc)
    (p1 p0:Parameters)(F1 F0:Plane→Plane)
    (hp1:p1.1∈smallSaddleBox)(hp0:p0.1∈smallSaddleBox)
    (hξ1:‖p1.2.2‖≤1/16)(hξ0:‖p0.2.2‖≤1/16)
    (hM:0≤M)(hD:0≤D)
    (hF1:∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ F1 x)
    (hF0:∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ F0 x)
    (hFM:∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ F1 x‖≤M)
    (hFD:∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ (F1-F0) x‖≤D):
    let Δ:=‖p1-p0‖
    let Y1:=inverseConfiguration p1
    let Y0:=inverseConfiguration p0
    let S:=‖SourceShapeProjection.projected p1 F1-SourceShapeProjection.projected p0 F0‖
    let P:=|SourcePhaseProjection.projected p1 F1-SourcePhaseProjection.projected p0 F0|
    let X:=‖SourceOffsetProjection.projected Y1 F1-SourceOffsetProjection.projected Y0 F0‖
    S≤Cs*(M*Δ+D) ∧ P≤Cp*(M*Δ+D) ∧
    X≤2*Cc*M*Δ+4*D ∧
    S+P+X≤(Cs+Cp+2*Cc)*M*Δ+(Cs+Cp+4)*D:=by
  dsimp only
  have hDiff (x:Plane)(hx:x∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (F1-F0) x:=(hF1 x hx).sub (hF0 x hx)
  have hS:=hStatic.1 p1 p0 F1 F0 M D hp1 hp0 hξ1 hξ0 hF1 hFM hDiff hFD
  have hP:=hStatic.2.1 p1 p0 F1 F0 M D hp1 hp0 hξ1 hξ0 hF1 hFM hDiff hFD
  have hConfig:=hStatic.2.2 p1 p0 hp1 hp0 hξ1 hξ0
  have hPoints (p:Parameters)(hp:p.1∈smallSaddleBox)(hξ:‖p.2.2‖≤1/16)(i:Fin 4):
      inverseConfiguration p i∈Metric.closedBall (0:Plane) 2:=by
    have hA:|p.1.1-1|≤1/16:=abs_le.mpr ⟨by linarith only [hp.1.1],by linarith only [hp.1.2]⟩
    have hU:|p.1.2.1|≤1/16:=abs_le.mpr ⟨by linarith only [hp.2.1.1],hp.2.1.2⟩
    have hV:|p.1.2.2|≤1/16:=abs_le.mpr ⟨by linarith only [hp.2.2.1],hp.2.2.2⟩
    simpa only [Metric.mem_closedBall,dist_zero_right,inverseConfiguration] using
      (CenteredGeometry.source_box_geometry _ _ _ _ _ hA hU hV hξ).2.1 i
  have hOffset:=SourceOffsetProjection.comparison (hPoints p0 hp0 hξ0) (hPoints p1 hp1 hξ1)
    hF0 hF1 hM hD hFM hFD
  have hNonneg:0≤M*‖inverseConfiguration p1-inverseConfiguration p0‖+2*D:=
    add_nonneg (mul_nonneg hM (norm_nonneg _)) (mul_nonneg (by norm_num) hD)
  have hX:‖SourceOffsetProjection.projected (inverseConfiguration p1) F1-
      SourceOffsetProjection.projected (inverseConfiguration p0) F0‖≤
      2*Cc*M*‖p1-p0‖+4*D:=by
    calc
      _≤‖SourceOffsetProjection.Loff‖*(M*‖inverseConfiguration p1-inverseConfiguration p0‖+2*D):=hOffset
      _≤2*(M*‖inverseConfiguration p1-inverseConfiguration p0‖+2*D):=
        mul_le_mul_of_nonneg_right SourceOffsetProjection.norm_Loff_le_two hNonneg
      _≤2*(M*(Cc*‖p1-p0‖)+2*D):=mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hConfig hM) le_rfl) (by norm_num)
      _=2*Cc*M*‖p1-p0‖+4*D:=by ring
  refine ⟨hS,hP,hX,?_⟩
  exact ((add_le_add (add_le_add hS hP) hX).trans_eq (by ring))


private theorem parameters_le_maximum {q L κ Λ:ℝ}
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) {n:ℕ}
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)(G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (t:ℝ)(k:Fin n):
    ‖actualParameters q L (μ 1) k (Φ k.castSucc 1) t-
      actualParameters q L (μ 0) k (Φ k.castSucc 0) t‖≤coordinateMaximum q L κ Λ μ n Φ G t:=by
  let b:=fun h j i=>center (μ h j i t)
  let D:=fun (j:Fin n) i=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j i 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j i 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let f:=fun j:Fin n=>max (Real.toNNReal ‖alignedCenterDifference L b n j‖)
    (max (Real.toNNReal ‖actualParameters q L (μ 1) j (Φ j.castSucc 1) t-
      actualParameters q L (μ 0) j (Φ j.castSucc 0) t‖)
      ((Finset.univ:Finset (Fin 4)).sup (fun i=>Real.toNNReal (D j i))))
  have hSup:Real.toNNReal ‖actualParameters q L (μ 1) k (Φ k.castSucc 1) t-
      actualParameters q L (μ 0) k (Φ k.castSucc 0) t‖≤Finset.univ.sup f:=
    (le_max_left _ _).trans ((le_max_right _ _).trans (Finset.le_sup (f:=f) (Finset.mem_univ k)))
  exact (Real.le_coe_toNNReal _).trans (show
      ((Real.toNNReal ‖actualParameters q L (μ 1) k (Φ k.castSucc 1) t-
      actualParameters q L (μ 0) k (Φ k.castSucc 0) t‖):ℝ)≤
        ((Finset.univ.sup f:NNReal):ℝ) from NNReal.coe_le_coe.mpr hSup)


private theorem upper_projections_at {Cs Cp Cc:ℝ} (hCs:0≤Cs) (hCp:0≤Cp) (hCc:0≤Cc)
    (hStatic:NthStaticBounds Cs Cp Cc) {q L δ κ Λ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:0≤δ) (hδmax:δ≤1/64) {n:ℕ} (k:Fin n)
    {N:Fin 2→ℕ} (hnN:∀h,n≤N h)
    {H:Fin 2→ℝ} {Ω:Fin 2→ℝ→Plane→ℝ} {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h)
      (fun s=>canonicalVelocity (Ω h s)) (X h) (Y h))
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h m,m≤N h→∀i,Flow.ExactTransportOn (H h) (μ h m i) (μ₀ h m i) (X h))
    (h1:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) 1 volume)
    (hTop:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) ⊤ volume)
    (hpos:∀h m,m≤N h→∀i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ h m i y)
    (hmass:∀h m,m≤N h→∀i,(∫y:Plane,μ₀ h m i y)=1)
    (t:ℝ) (ht:∀h,t∈Icc (0:ℝ) (H h)) (Z:Fin 2→Plane)
    (hcarrier:∀h m,m≤N h→∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)→μ h m i t y=0)
    (hBall:2*Scales.d q L k≤δ*Scales.R L k)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→WeightedWienerSpace.Space ℤ):
    let b:=fun h m i=>center (μ h m i t)
    let c:=fun h m=>SourceRigidResidual.mean (b h m)
    let d:=Scales.d q L k
    let p:=fun h=>actualParameters q L (μ h) k (Φ k.castSucc h) t
    (∀h,(p h).1∈smallSaddleBox ∧ ‖(p h).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density d 1 (μ h k i t)))=inverseTuple (p h))→
    let U:=fun h=>HierarchyNormalizedRemoteSplit.upper q L (N h) n ConfigurationField.strength (μ h) t
    let F:=fun h (z:Plane)=>(Scales.tau q L n/d) • (U h (c h k+d • z)-U h (c h k))
    let y:=fun h i=>center (density d 1 (μ h k i t))
    let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
    let yc:=fun h i=>y h i-m h
    let ω:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*ConfigurationField.strength i) (fun i=>μ h j i t)
    let I:=fun h j=>∫w:Plane,ω h j w • w
    let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
      ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
      ∑i:Fin 4,variance (μ h j i t)
    let J:=fun h=>Finset.Ico (n+1) (N h+1)
    let M:=fun h=>16*(Scales.tau q L n/(Scales.R L n)^3)*(∑j∈J h,‖I h j‖)+
      96*(Scales.tau q L n/(Scales.R L n)^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
    let D:=M 0+M 1
    let A:=Scales.tau q L n*Scales.h L^Scales.beta q
    let E:=coordinateMaximum q L κ Λ μ n Φ G t
    let S:=‖SourceShapeProjection.projected (p 1) (F 1)-SourceShapeProjection.projected (p 0) (F 0)‖
    let P:=|SourcePhaseProjection.projected (p 1) (F 1)-SourcePhaseProjection.projected (p 0) (F 0)|
    let O:=‖SourceOffsetProjection.projected (yc 1) (F 1)-SourceOffsetProjection.projected (yc 0) (F 0)‖
    (∀h i,Integrable (fun w:Plane=>μ h k i t w • w) volume ∧
      Integrable (fun w:Plane=>density d 1 (μ h k i t) w • w) volume ∧ y h i=d⁻¹ • b h k i) ∧
    (∀h,m h=d⁻¹ • c h k) ∧ (∀h,yc h=inverseConfiguration (p h)) ∧
    (∀h,F h 0=0) ∧
    (∀z:Plane,‖z‖≤2→
      (∀h,HasFDerivAt (F h) (Scales.tau q L n • fderiv ℝ (U h) (c h k+d • z)) z ∧
        ‖fderiv ℝ (F h) z‖≤64*A) ∧
      HasFDerivAt (F 1-F 0) (Scales.tau q L n •
        (fderiv ℝ (U 1) (c 1 k+d • z)-fderiv ℝ (U 0) (c 0 k+d • z))) z ∧
      ‖fderiv ℝ (F 1-F 0) z‖≤D) ∧
    ‖p 1-p 0‖≤E ∧ S≤Cs*(64*A*E+D) ∧ P≤Cp*(64*A*E+D) ∧
    O≤128*Cc*A*E+4*D ∧
    S+P+O≤64*(Cs+Cp+2*Cc)*A*E+(Cs+Cp+4)*D:=by
  dsimp only
  let b:=fun h m i=>center (μ h m i t)
  let c:=fun h m=>SourceRigidResidual.mean (b h m)
  let d:=Scales.d q L k
  let p:=fun h=>actualParameters q L (μ h) k (Φ k.castSucc h) t
  have hRaw:=normalized_upper_on_mean_ball hq hL hScale hδ hδmax k hnN hflow μ μ₀
    htr h1 hTop hpos hmass t ht Z hcarrier hBall
  have hkN (h:Fin 2):(k:ℕ)≤N h:=k.isLt.le.trans (hnN h)
  have hMom (h:Fin 2) (i:Fin 4):Integrable (fun w:Plane=>μ h k i t w • w) volume ∧
      Integrable (fun w:Plane=>density d 1 (μ h k i t) w • w) volume ∧
      center (density d 1 (μ h k i t))=d⁻¹ • b h k i:=by
    have hh:=hRaw.1.1 h k (hkN h) i
    exact ⟨hh.2.2.2.2.1,hh.2.2.2.2.2.1,hh.2.2.2.2.2.2.1⟩
  intro hParam
  let U:=fun h=>HierarchyNormalizedRemoteSplit.upper q L (N h) n ConfigurationField.strength (μ h) t
  let F:=fun h (z:Plane)=>(Scales.tau q L n/d) • (U h (c h k+d • z)-U h (c h k))
  let y:=fun h i=>center (density d 1 (μ h k i t))
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let yc:=fun h i=>y h i-m h
  let ω:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*ConfigurationField.strength i) (fun i=>μ h j i t)
  let I:=fun h j=>∫w:Plane,ω h j w • w
  let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
    ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
    ∑i:Fin 4,variance (μ h j i t)
  let J:=fun h=>Finset.Ico (n+1) (N h+1)
  let M:=fun h=>16*(Scales.tau q L n/(Scales.R L n)^3)*(∑j∈J h,‖I h j‖)+
    96*(Scales.tau q L n/(Scales.R L n)^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
  let D:=M 0+M 1
  let A:=Scales.tau q L n*Scales.h L^Scales.beta q
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  have hA:0≤A:=mul_nonneg (Scales.tau_pos q L n).le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hMean (h:Fin 2):m h=d⁻¹ • c h k:=by
    dsimp only [m,c,SourceRigidResidual.mean,y]
    rw [(hMom h 0).2.2,(hMom h 1).2.2,(hMom h 2).2.2,(hMom h 3).2.2]
    simp only [Vortex.centroid,←smul_add,smul_div_assoc]
  have hY (h:Fin 2):yc h=inverseConfiguration (p h):=by
    have hRec:=OffsetErrors.configuration_reconstruction (y h)
    rw [(hParam h).2.2] at hRec
    change (fun i=>m h+inverseConfiguration (p h) i)=y h at hRec
    funext i
    dsimp only [yc]
    rw [←congrFun hRec i,add_sub_cancel_left]
  have hP:‖p 1-p 0‖≤E:=parameters_le_maximum μ Φ G t k
  have hFields (z:Plane) (hz:‖z‖≤2):
      (∀h,HasFDerivAt (F h) (Scales.tau q L n • fderiv ℝ (U h) (c h k+d • z)) z ∧
        ‖fderiv ℝ (F h) z‖≤64*A) ∧
      HasFDerivAt (F 1-F 0) (Scales.tau q L n •
        (fderiv ℝ (U 1) (c 1 k+d • z)-fderiv ℝ (U 0) (c 0 k+d • z))) z ∧
      ‖fderiv ℝ (F 1-F 0) z‖≤D:=by
    have hN:=hRaw.2.2 z hz
    have hPoint:=hRaw.1.2.2.2.2.2 z hz
    have hDiff:HasFDerivAt (F 1-F 0) (Scales.tau q L n •
        (fderiv ℝ (U 1) (c 1 k+d • z)-fderiv ℝ (U 0) (c 0 k+d • z))) z:=by
      have hJ (h:Fin 2):HasFDerivAt (F h)
          (Scales.tau q L n • fderiv ℝ (U h) (c h k+d • z)) z:=(hN.1 h).1
      have hh:=(hJ 1).sub (hJ 0)
      rw [←smul_sub] at hh
      exact hh
    refine ⟨hN.1,hDiff,?_⟩
    rw [hDiff.fderiv,norm_smul,Real.norm_of_nonneg (Scales.tau_pos q L n).le,norm_sub_rev]
    exact hPoint.2.2.2.1.trans hPoint.2.2.2.2
  have hAbs (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (F h) z ∧ ‖fderiv ℝ (F h) z‖≤64*A:=by
    have hh:=(hFields z (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)).1 h
    exact ⟨hh.1.differentiableAt,hh.2⟩
  have hDiff (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      ‖fderiv ℝ (F 1-F 0) z‖≤D:=
    (hFields z (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)).2.2
  have hD:0≤D:=(norm_nonneg _).trans (hDiff 0 (by simp))
  have hGroup:=projection_group_bound hStatic (p 1) (p 0) (F 1) (F 0)
    (hParam 1).1 (hParam 0).1 (hParam 1).2.1 (hParam 0).2.1
    (mul_nonneg (by norm_num) hA) hD
    (fun z hz=>(hAbs 1 z hz).1) (fun z hz=>(hAbs 0 z hz).1)
    (fun z hz=>(hAbs 1 z hz).2) hDiff
  rw [←hY 1,←hY 0] at hGroup
  have hCommon:64*A*‖p 1-p 0‖+D≤64*A*E+D:=
    add_le_add (mul_le_mul_of_nonneg_left hP (mul_nonneg (by norm_num) hA)) le_rfl
  refine ⟨hMom,hMean,hY,hRaw.2.1,hFields,hP,
    hGroup.1.trans (mul_le_mul_of_nonneg_left hCommon hCs),
    hGroup.2.1.trans (mul_le_mul_of_nonneg_left hCommon hCp),?_,?_⟩
  · exact (hGroup.2.2.1.trans (add_le_add
      (mul_le_mul_of_nonneg_left hP (by positivity)) le_rfl)).trans_eq (by ring)
  · exact (hGroup.2.2.2.trans (add_le_add
      (mul_le_mul_of_nonneg_left hP (by positivity)) le_rfl)).trans_eq (by ring)

end EulerLean.Patch.SelectedUpperMeanBallGradientHelper

namespace EulerLean.Patch.SelectedNthMeanBallGradientHelper
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex FullChartSmooth
open CanonicalSpatialRescaling HierarchyNthSourceGradientClock HierarchyAlignedPositions
open HierarchyQuietSelectedLowerCoordinateC1 WeightedWienerSpace CircularMultiplier
open scoped Topology ENNReal

private theorem nth_given_static {Cs Cp Cc:ℝ} (hCs:0<Cs) (hCp:0<Cp) (hCc:1≤Cc)
    (hStatic:NthStaticBounds Cs Cp Cc):NthProjectionCapability Cs Cp Cc:=by
  have hShape:=hStatic.1
  have hPhase:=hStatic.2.1
  have hConfig:=hStatic.2.2
  intro q L δ κ Λ hq hL hScale hδ hδmax n k N hnN H Ω X Y hflow μ μ₀ htr h1 hTop hpos hmass
    t ht Z hcarrier hBall Φ G
  dsimp only
  let b:=HierarchyAlignedSourceQuantitiesC1.configuration μ t
  let c:=fun h m=>SourceRigidResidual.mean (b h m)
  let d:=Scales.d q L k
  let p:=fun h=>actualParameters q L (μ h) k (Φ k.castSucc h) t
  -- ONE actual raw query supplies probabilities and BOTH first rows before chart use.
  have hRaw:=nth_on_mean_ball (κ:=κ) (Λ:=Λ) hq hL hScale hδ hδmax k hnN hflow μ μ₀
    htr h1 hTop hpos hmass t ht Z hcarrier hBall Φ G
  have hkN (h:Fin 2):(k:ℕ)≤N h:=k.isLt.le.trans (hnN h)
  have hMom (h:Fin 2)(i:Fin 4):Integrable (fun x:Plane=>μ h k i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h k i t) x • x) volume ∧
      center (density d 1 (μ h k i t))=d⁻¹ • b h k i:=by
    have hh:=hRaw.1 h k (hkN h) i
    exact ⟨hh.2.2.2.2.1,hh.2.2.2.2.2.1,hh.2.2.2.2.2.2.1⟩
  intro hParam
  let U:=fun h=>HierarchyVelocitySplitting.configuration q L ConfigurationField.strength
    (fun m i=>μ h m i t) n
  let F:=fun h (z:Plane)=>(Scales.tau q L n/d) • (U h (c h k+d • z)-U h (c h k))
  let y:=fun h i=>center (density d 1 (μ h k i t))
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let yc:=fun h i=>y h i-m h
  let A:=Scales.tau q L n*Scales.h L^Scales.beta q
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  let Q:=shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let V:=varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let D:=256*A*E+16*Scales.positionRatio q L n^3*Q+1408*Scales.eta q L n^2*V
  have hd:0<d:=Scales.d_pos q L k
  have hτ:=Scales.tau_pos q L n
  have hA:0≤A:=mul_nonneg hτ.le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hMean (h:Fin 2):m h=d⁻¹ • c h k:=by
    dsimp only [m,c,SourceRigidResidual.mean,y]
    rw [(hMom h 0).2.2,(hMom h 1).2.2,(hMom h 2).2.2,(hMom h 3).2.2]
    simp only [Vortex.centroid,←smul_add,smul_div_assoc]
  have hY (h:Fin 2):yc h=inverseConfiguration (p h):=by
    have hRec:=OffsetErrors.configuration_reconstruction (y h)
    rw [(hParam h).2.2] at hRec
    change (fun i=>m h+inverseConfiguration (p h) i)=y h at hRec
    funext i
    dsimp only [yc]
    rw [←congrFun hRec i,add_sub_cancel_left]
  have hP:‖p 1-p 0‖≤E:=parameters_le_maximum μ Φ G t k
  have hFields (z:Plane)(hz:‖z‖≤2):
      (∀h i,Integrable (fun w:Plane=>μ h n i t w • kernel (c h k+d • z-w)) volume ∧
        Integrable (fun w:Plane=>μ h n i t w • KernelGradient.gradient (c h k+d • z-w)) volume) ∧
      (∀h,HasFDerivAt (F h) (Scales.tau q L n • fderiv ℝ (U h) (c h k+d • z)) z ∧
        ‖fderiv ℝ (F h) z‖≤64*A) ∧
      HasFDerivAt (F 1-F 0) (Scales.tau q L n •
        (fderiv ℝ (U 1) (c 1 k+d • z)-fderiv ℝ (U 0) (c 0 k+d • z))) z ∧
      ‖fderiv ℝ (F 1-F 0) z‖≤D:=by
    have hPoint:=hRaw.2.2 z hz
    have hAbs (h:Fin 2):=HierarchyNthSourceAbsoluteGradientC1.at_point hq hL hScale hδ.le hδmax k.isLt
      (fun i=>μ h n i t) (Z h) (c h k+d • z)
      (fun i=>memLp_one_iff_integrable.mp (hRaw.1 h n (hnN h) i).1)
      (fun i=>(hRaw.1 h n (hnN h) i).2.2.1)
      (fun i=>(hRaw.1 h n (hnN h) i).2.2.2.1)
      (fun i=>hcarrier h n (hnN h) i) (hPoint.1 h)
    have hUD (h:Fin 2):DifferentiableAt ℝ (U h) (c h k+d • z):=by
      fin_cases h
      · exact hPoint.2.2.1.2.1.differentiableAt
      · exact hPoint.2.2.1.2.2.1.differentiableAt
    have hFJet (h:Fin 2):HasFDerivAt (F h)
        (Scales.tau q L n • fderiv ℝ (U h) (c h k+d • z)) z:=by
      have hAffine:HasFDerivAt (fun w:Plane=>c h k+d • w)
          (d • ContinuousLinearMap.id ℝ Plane) z:=
        ((ContinuousLinearMap.id ℝ Plane).hasFDerivAt.const_smul d).const_add _
      have hh:=(((hUD h).hasFDerivAt.comp z hAffine).sub_const (U h (c h k))).const_smul
        (Scales.tau q L n/d)
      convert! hh using 1
      ext v
      simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
        map_smul,smul_smul,div_mul_cancel₀ _ hd.ne']
    have hFnorm (h:Fin 2):‖fderiv ℝ (F h) z‖≤64*A:=by
      rw [(hFJet h).fderiv,norm_smul,Real.norm_of_nonneg hτ.le]
      exact (hAbs h).2.2
    have hDiff:HasFDerivAt (F 1-F 0) (Scales.tau q L n •
        (fderiv ℝ (U 1) (c 1 k+d • z)-fderiv ℝ (U 0) (c 0 k+d • z))) z:=by
      simpa only [smul_sub] using (hFJet 1).sub (hFJet 0)
    refine ⟨fun h i=>(hAbs h).1 i,fun h=>⟨hFJet h,hFnorm h⟩,hDiff,?_⟩
    rw [hDiff.fderiv,norm_smul,Real.norm_of_nonneg hτ.le,norm_sub_rev]
    simpa only [D,A,mul_assoc] using hPoint.2.2.2
  have hAbs (h:Fin 2)(z:Plane)(hz:z∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (F h) z ∧ ‖fderiv ℝ (F h) z‖≤64*A:=by
    have hh:=(hFields z (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)).2.1 h
    exact ⟨hh.1.differentiableAt,hh.2⟩
  have hDiff (z:Plane)(hz:z∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (F 1-F 0) z ∧ ‖fderiv ℝ (F 1-F 0) z‖≤D:=by
    have hh:=hFields z (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)
    exact ⟨hh.2.2.1.differentiableAt,hh.2.2.2⟩
  have hD:0≤D:=(norm_nonneg _).trans (hDiff 0 (by simp)).2
  have hCommon:64*A*‖p 1-p 0‖+D≤
      320*A*E+16*Scales.positionRatio q L n^3*Q+1408*Scales.eta q L n^2*V:=by
    have hh:=mul_le_mul_of_nonneg_left hP (mul_nonneg (by norm_num:(0:ℝ)≤64) hA)
    dsimp only [D]
    nlinarith only [hh]
  have hS:=hShape (p 1) (p 0) (F 1) (F 0) (64*A) D
    (hParam 1).1 (hParam 0).1 (hParam 1).2.1 (hParam 0).2.1
    (fun z hz=>(hAbs 1 z hz).1) (fun z hz=>(hAbs 1 z hz).2)
    (fun z hz=>(hDiff z hz).1) (fun z hz=>(hDiff z hz).2)
  have hPh:=hPhase (p 1) (p 0) (F 1) (F 0) (64*A) D
    (hParam 1).1 (hParam 0).1 (hParam 1).2.1 (hParam 0).2.1
    (fun z hz=>(hAbs 1 z hz).1) (fun z hz=>(hAbs 1 z hz).2)
    (fun z hz=>(hDiff z hz).1) (fun z hz=>(hDiff z hz).2)
  have hPoints (h:Fin 2)(i:Fin 4):yc h i∈Metric.closedBall (0:Plane) 2:=by
    rw [hY h]
    have hp:=(hParam h).1
    have hAa:|((p h).1).1-1|≤1/16:=abs_le.mpr ⟨by linarith only [hp.1.1],by linarith only [hp.1.2]⟩
    have hU:|((p h).1).2.1|≤1/16:=abs_le.mpr ⟨by linarith only [hp.2.1.1],hp.2.1.2⟩
    have hV:|((p h).1).2.2|≤1/16:=abs_le.mpr ⟨by linarith only [hp.2.2.1],hp.2.2.2⟩
    simpa only [Metric.mem_closedBall,dist_zero_right,inverseConfiguration] using
      (CenteredGeometry.source_box_geometry _ _ _ _ _ hAa hU hV (hParam h).2.1).2.1 i
  have hConfigNorm:‖yc 1-yc 0‖≤Cc*‖p 1-p 0‖:=by
    rw [hY 1,hY 0]
    exact hConfig (p 1) (p 0) (hParam 1).1 (hParam 0).1 (hParam 1).2.1 (hParam 0).2.1
  have hO:=SourceOffsetProjection.comparison (hPoints 0) (hPoints 1)
    (fun z hz=>(hAbs 0 z hz).1) (fun z hz=>(hAbs 1 z hz).1)
    (mul_nonneg (by norm_num) hA) hD
    (fun z hz=>(hAbs 1 z hz).2) (fun z hz=>(hDiff z hz).2)
  refine ⟨hMom,hMean,hY,?_,hFields,hP,
    hS.trans (mul_le_mul_of_nonneg_left hCommon hCs.le),
    hPh.trans (mul_le_mul_of_nonneg_left hCommon hCp.le),?_⟩
  · intro h;simp only [smul_zero,add_zero,sub_self]
  · have hNorm:0≤64*A*‖yc 1-yc 0‖+2*D:=add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hA) (norm_nonneg _))
      (mul_nonneg (by norm_num) hD)
    have hBound:=hO.trans (mul_le_mul_of_nonneg_right SourceOffsetProjection.norm_Loff_le_two hNorm)
    have hConfigE:=hConfigNorm.trans (mul_le_mul_of_nonneg_left hP (zero_le_one.trans hCc))
    have hPaid:=hBound.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hConfigE (mul_nonneg (by norm_num) hA)) le_rfl)
      (by norm_num:(0:ℝ)≤2))
    exact hPaid.trans_eq (by dsimp only [D];ring)

end EulerLean.Patch.SelectedNthMeanBallGradientHelper

namespace EulerLean.Patch.SelectedFullyPaidCoarseSlopeHelper
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex FullChartSmooth ConfigurationField
open CanonicalSpatialRescaling HierarchyAlignedPositions HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCoarseComparisonC1
open WeightedWienerSpace CircularMultiplier
open scoped ENNReal Topology

private theorem sum_payments_scalar_identity (internal common nth upper A E fine var tails patch:ℝ):
    (((internal+common*A*E)+(nth*A*E+fine+var))+(upper*A*E+tails))+patch=
      internal+(common+nth+upper)*A*E+fine+var+tails+patch:=by ring

private theorem replace_gradient_scalar_identity (shared factor cost etaPow C τ S H:ℝ):
    (shared+factor*(cost+C*τ*etaPow*S))+(factor*C*etaPow)*(H-τ*S)=
      shared+factor*(cost+C*etaPow*H):=by ring

private theorem common_group_at {Csh Cph q L T κ Λ τStar Cy:ℝ} {n:ℕ}
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hCommon:CommonProjectionData Csh Cph q L T κ Λ τStar Cy strength μ n Φ G)
    (j:Fin n) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (hClock:∀k:Fin n,t/Scales.tau q L k≤τStar):
    let d:=Scales.d q L j
    let τn:=Scales.tau q L n
    let b:=fun h k i=>center (μ h k i t)
    let c:=fun h k=>HierarchyAlignedPositions.center b h k
    let Y:=fun h=>normalizedPosition q L b h j
    let p:=fun h=>actualParameters q L (μ h) j (Φ j.castSucc h) t
    let U:=fun h=>HierarchyCommonObserverRemoteSplit.commonLower q L n j strength (μ h) t
    let F:=fun h z=>(τn/d) • (U h (c h j+d • z)-U h (c h j))
    let A:=τn*Scales.h L^Scales.beta q
    let E:=coordinateMaximum q L κ Λ μ n Φ G t
    ‖SourceShapeProjection.projected (p 1) (F 1)-SourceShapeProjection.projected (p 0) (F 0)‖+
      |SourcePhaseProjection.projected (p 1) (F 1)-SourcePhaseProjection.projected (p 0) (F 0)|+
      ‖SourceOffsetProjection.projected (Y 1) (F 1)-SourceOffsetProjection.projected (Y 0) (F 0)‖≤
      ((Csh+Cph)*(32+135168*(6+4*Cy))+64*Cy+540672*(6+4*Cy))*A*E:=by
  dsimp only
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let τn:=Scales.tau q L n
  let rho:=τn/τ
  let b:=fun h k i=>center (μ h k i t)
  let c:=fun h k=>HierarchyAlignedPositions.center b h k
  let Y:=fun h=>normalizedPosition q L b h j
  let p:=fun h=>actualParameters q L (μ h) j (Φ j.castSucc h) t
  let K:Finset (Fin n):=Finset.univ.filter (fun k:Fin n=>(k:ℕ)≠(j:ℕ))
  let Ufin:=fun h x=>∑k∈K,HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ h k i t) k x
  let U:=fun h=>HierarchyCommonObserverRemoteSplit.commonLower q L n j strength (μ h) t
  let Fn:=fun h z=>(τ/d) • (Ufin h (c h j+d • z)-Ufin h (c h j))
  let F:=fun h z=>(τn/d) • (U h (c h j+d • z)-U h (c h j))
  have hField (h:Fin 2):F h=rho • Fn h:=by
    funext z
    dsimp only [F,U,Fn,Pi.smul_apply]
    rw [HierarchyCommonObserverRemoteSplit.commonLower_eq_fin,
      HierarchyCommonObserverRemoteSplit.commonLower_eq_fin,smul_smul]
    congr 1
    dsimp only [rho]
    have hτ:τ≠0:=(Scales.tau_pos q L j).ne'
    have hd:d≠0:=(Scales.d_pos q L j).ne'
    field_simp [hτ,hd]
  have hAt:=hCommon j t ht hClock
  have hS:‖SourceShapeProjection.projected (p 1) (F 1)-SourceShapeProjection.projected (p 0) (F 0)‖≤
      Csh*(32+135168*(6+4*Cy))*(τn*Scales.h L^Scales.beta q)*coordinateMaximum q L κ Λ μ n Φ G t:=by
    rw [hField 1,hField 0,SourceShapeProjection.projected_smul,SourceShapeProjection.projected_smul,←smul_sub]
    exact hAt.1
  have hP:|SourcePhaseProjection.projected (p 1) (F 1)-SourcePhaseProjection.projected (p 0) (F 0)|≤
      Cph*(32+135168*(6+4*Cy))*(τn*Scales.h L^Scales.beta q)*coordinateMaximum q L κ Λ μ n Φ G t:=by
    rw [hField 1,hField 0,SelectedObservedProjectionGroupClockHelper.phase_projected_smul,
      SelectedObservedProjectionGroupClockHelper.phase_projected_smul,←smul_sub]
    exact hAt.2.1
  have hO:‖SourceOffsetProjection.projected (Y 1) (F 1)-SourceOffsetProjection.projected (Y 0) (F 0)‖≤
      (64*Cy+540672*(6+4*Cy))*(τn*Scales.h L^Scales.beta q)*coordinateMaximum q L κ Λ μ n Φ G t:=by
    rw [hField 1,hField 0,SourceOffsetProjection.projected_smul,SourceOffsetProjection.projected_smul,←smul_sub]
    exact hAt.2.2
  exact (add_le_add (add_le_add hS hP) hO).trans_eq (by ring)

end EulerLean.Patch.SelectedFullyPaidCoarseSlopeHelper

namespace EulerLean.Patch.SelectedFullyPaidCoarseSlopeHelper
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex FullChartSmooth ConfigurationField
open CanonicalSpatialRescaling HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCoarseComparisonC1
open HierarchyMatchedLowerPointRemainderC1 WeightedWienerSpace CircularMultiplier
open scoped ENNReal Topology

private theorem patch_group_at {q L T κ Λ R M C τStar Cy Cphase Ccompare Caction Cpatch:ℝ}
    {n N:ℕ} (hCy:0≤Cy) (hM:0≤M) (hC:0≤C)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hShape:CoarseShapePatchData q L T κ Λ R M C τStar Cy Caction (fun _=>N) strength μ n Φ G)
    (hPhase:CoarsePhasePatchData q L T κ Λ R M C τStar Cy Cpatch (fun _=>N) strength μ n Φ G)
    (j:Fin n) (hPoint:PointRemainderData q L T κ Λ R M C (1/2) τStar (fun _=>N) strength μ j (G j))
    (t:ℝ) (ht:t∈Icc (0:ℝ) T) (hClock:∀k:Fin n,t/Scales.tau q L k≤τStar):
    let d:=Scales.d q L j
    let τ:=Scales.tau q L j
    let τn:=Scales.tau q L n
    let η:=Scales.eta q L j
    let b:=fun h i u=>center (μ h j i u)
    let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L N j i strength (fun k l=>μ h k l u)
    let remote:=fun h u=>HierarchyExteriorFiniteGradient.field q L N j strength (fun k l=>μ h k l u)
    let point:=fun h i u=>∑l∈Finset.univ.erase i,(Scales.Gamma q L j*strength l) • kernel (b h i u-b h l u)
    let r:=fun h i u=>(∫x:Plane,μ h j i u x • Vp h i u x)-(remote h u (b h i u)+point h i u)
    let eObs:=fun h i=>(τn/d) • r h i t
    let A:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i) (b 0 i) (b 1 i) t
    let p:=fun h=>actualParameters q L (μ h) j (Φ j.castSucc h) t
    let E:=coordinateMaximum q L κ Λ μ n Φ G t
    let Cabs:=4*HierarchyCentroidAverage.hessianConstant (1/2)+256/(1/2:ℝ)^3
    let cost:=(4*C*M+3244032+2359296*Cy+Cabs)*(τn/τ)*η^2*E+C*τn*η^4*(∑i:Fin 4,A i)
    ‖HierarchySourceShapeResidualC1.patch (p 1) (eObs 1)-HierarchySourceShapeResidualC1.patch (p 0) (eObs 0)‖+
      |HierarchySourcePhaseResidualC1.patch (p 1) (eObs 1)-HierarchySourcePhaseResidualC1.patch (p 0) (eObs 0)|+
      ‖SourceOffsetProjection.Loff (eObs 1-eObs 0)‖≤(Caction+Cpatch+2)*cost:=by
  dsimp only
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let τn:=Scales.tau q L n
  let η:=Scales.eta q L j
  let b:=fun h i u=>center (μ h j i u)
  let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L N j i strength (fun k l=>μ h k l u)
  let remote:=fun h u=>HierarchyExteriorFiniteGradient.field q L N j strength (fun k l=>μ h k l u)
  let point:=fun h i u=>∑l∈Finset.univ.erase i,(Scales.Gamma q L j*strength l) • kernel (b h i u-b h l u)
  let r:=fun h i u=>(∫x:Plane,μ h j i u x • Vp h i u x)-(remote h u (b h i u)+point h i u)
  let eObs:=fun h i=>(τn/d) • r h i t
  let A:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i) (b 0 i) (b 1 i) t
  let p:=fun h=>actualParameters q L (μ h) j (Φ j.castSucc h) t
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  let Cabs:=4*HierarchyCentroidAverage.hessianConstant (1/2)+256/(1/2:ℝ)^3
  let cost0:=(4*C*M+3244032+2359296*Cy)*(τn/τ)*η^2*E+C*τn*η^4*(∑i:Fin 4,A i)
  let cost:=(4*C*M+3244032+2359296*Cy+Cabs)*(τn/τ)*η^2*E+C*τn*η^4*(∑i:Fin 4,A i)
  have hS:‖HierarchySourceShapeResidualC1.patch (p 1) (eObs 1)-
      HierarchySourceShapeResidualC1.patch (p 0) (eObs 0)‖≤Caction*cost:=
    hShape j t ht hClock
  have hPhaseAt:=hPhase j t ht hClock
  have hP:|HierarchySourcePhaseResidualC1.patch (p 1) (eObs 1)-
      HierarchySourcePhaseResidualC1.patch (p 0) (eObs 0)|≤Cpatch*cost:=by
    have hh:=hPhaseAt.2.2.2.2.2
    rw [hPhaseAt.2.2.1 1,hPhaseAt.2.2.1 0] at hh
    exact hh
  have hOffset:=SelectedCoarseOffsetPatchPaymentHelper.offset_patch_coarse_at hCy hM hC
    (fun _=>N) strength (fun l=>by fin_cases l <;> norm_num [strength]) μ Φ G hActual j hPoint t ht hClock
  have hE:0≤E:=(norm_nonneg _).trans (SelectedNthMeanBallGradientHelper.parameters_le_maximum μ Φ G t j)
  have hCabs:0≤Cabs:=by dsimp only [Cabs,HierarchyCentroidAverage.hessianConstant];positivity
  have hCost:cost0≤cost:=by
    have hRho:0≤τn/τ:=div_nonneg (Scales.tau_pos q L n).le (Scales.tau_pos q L j).le
    have hExtra:0≤Cabs*(τn/τ)*η^2*E:=
      mul_nonneg (mul_nonneg (mul_nonneg hCabs hRho) (sq_nonneg _)) hE
    have hh:cost0≤cost0+Cabs*(τn/τ)*η^2*E:=le_add_of_nonneg_right hExtra
    exact hh.trans_eq (by dsimp only [cost0,cost];ring)
  have hO:‖SourceOffsetProjection.Loff (eObs 1-eObs 0)‖≤2*cost:=
    hOffset.2.2.trans (mul_le_mul_of_nonneg_left hCost (by norm_num))
  exact (add_le_add (add_le_add hS hP) hO).trans_eq (by ring)

end EulerLean.Patch.SelectedFullyPaidCoarseSlopeHelper

namespace EulerLean.Patch.SelectedFullyPaidCoarseSlopeHelper
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex FullChartSmooth ConfigurationField
open CanonicalSpatialRescaling SourceNormalizationJetsC1 TransportMoment ClusterCorrectedTransport
open HierarchyAlignedPositions HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCoarseComparisonC1
open HierarchyMatchedLowerPointRemainderC1 WeightedWienerSpace CircularMultiplier
open scoped ENNReal Topology

def paidBudget (q L κ Λ t R M C Cy Csh Cph Caction Cpatch Cs Cp Cc
    Ccentral CqShape CqPhase Clinear:ℝ) (n N:ℕ) (j:Fin n)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):ℝ:=
  let A:=Scales.tau q L n*Scales.h L^Scales.beta q
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  let rho:=Scales.tau q L n/Scales.tau q L j
  let K:=Ccentral+3*Clinear+(33/256)*(CqShape+CqPhase)
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let V:=HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let b:=fun h m i=>center (μ h m i t)
  let c:=fun h m=>SourceRigidResidual.mean (b h m)
  let ω:=fun h m=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L m*strength i) (fun i=>μ h m i t)
  let I:=fun h m=>∫y:Plane,ω h m y • y
  let B:=fun h m=>‖GeneralPairs.d₁ (b h m)‖*(‖GeneralPairs.m₁ (b h m)-c h m‖+‖GeneralPairs.d₁ (b h m)‖)+
    ‖GeneralPairs.d₂ (b h m)‖*(‖GeneralPairs.m₂ (b h m)-c h m‖+‖GeneralPairs.d₂ (b h m)‖)+
    ∑i:Fin 4,variance (μ h m i t)
  let J:=Finset.Ico (n+1) (N+1)
  let tail:=fun h=>16*(Scales.tau q L n/(Scales.R L n)^3)*(∑m∈J,‖I h m‖)+
    96*(Scales.tau q L n/(Scales.R L n)^4)*(∑m∈J,Scales.Gamma q L m*B h m)
  let bp:=fun h i u=>center (μ h j i u)
  let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L N j i strength (fun k l=>μ h k l u)
  let Ai:=fun i=>TranslatedGradientDifference.norm (Scales.d q L j*R) (Vp 0 i) (Vp 1 i) (bp 0 i) (bp 1 i) t
  let Cabs:=4*HierarchyCentroidAverage.hessianConstant (1/2)+256/(1/2:ℝ)^3
  let cost:=(4*C*M+3244032+2359296*Cy+Cabs)*rho*(Scales.eta q L j)^2*E+
    C*Scales.tau q L n*(Scales.eta q L j)^4*(∑i:Fin 4,Ai i)
  let common:=(Csh+Cph)*(32+135168*(6+4*Cy))+64*Cy+540672*(6+4*Cy)
  let nth:=320*(Cs+Cp)+128*Cc+1024
  let upper:=64*(Cs+Cp+2*Cc)
  rho*K*E+(common+nth+upper)*A*E+
    (16*(Cs+Cp)+64)*Scales.positionRatio q L n^3*Q+
    (1408*(Cs+Cp)+5632)*(Scales.eta q L n)^2*V+
    (Cs+Cp+4)*(tail 0+tail 1)+(Caction+Cpatch+2)*cost

private theorem fully_paid_at
    {Cs Cp Cc:ℝ} (hCs:0<Cs) (hCp:0<Cp) (hCc:1≤Cc)
    (hStaticNth:SelectedNthMeanBallGradientHelper.NthStaticBounds Cs Cp Cc)
    {q L δ T t tinObs sObs Cphase Cres Cquad Clinear Cscaled Cevt rQuiet CpatchQ Ccentral CqShape CqPhase:ℝ}
    (hStatic:CoarseFullRhsNormCapability Ccentral CqShape CqPhase)
    (hCcentral:0≤Ccentral) (hClinear:0≤Clinear) (hCqShape:0≤CqShape) (hCqPhase:0≤CqPhase)
    {κ Λ R M C τStar Cy CphaseLower Ccompare Csh Cph Caction Cpatch:ℝ}
    (hCy:0≤Cy) (hM:0≤M) (hC:0≤C)
    (hq:3≤q) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:0<δ) (hδmax:δ≤1/64) {n N:ℕ} (j:Fin n) (hnN:n≤N)
    {H:Fin 2→ℝ} (Ω:Fin 2→ℝ→Plane→ℝ) {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h) (fun s=>canonicalVelocity (Ω h s)) (X h) (Y h))
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h m,m≤N→∀i,Flow.ExactTransportOn (H h) (μ h m i) (μ₀ h m i) (X h))
    (h1:∀h m,m≤N→∀i,MemLp (μ₀ h m i) 1 volume)
    (hTop:∀h m,m≤N→∀i,MemLp (μ₀ h m i) ⊤ volume)
    (hpos:∀h m,m≤N→∀i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ h m i y)
    (hmass:∀h m,m≤N→∀i,(∫y:Plane,μ₀ h m i y)=1)
    (ht:t∈Ioo (0:ℝ) T) (htH:∀h,t∈Icc (0:ℝ) (H h))
    (hObs:time tinObs (Scales.tau q L n) sObs=t) (Z:Fin 2→Plane)
    (hcarrier:∀h m,m≤N→∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)→μ h m i t y=0)
    (hBall:2*Scales.d q L j≤δ*Scales.R L j)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hGiven:GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j)
      Cphase Cres Cquad Clinear Cscaled Cevt rQuiet CpatchQ j N Ω μ (Φ j.castSucc))
    (hPhase:ObservedPhaseData q L T t tinObs sObs Clinear Cquad Cres j n N Ω μ (Φ j.castSucc))
    (hFull:ObservedFullData q L t tinObs sObs j n N Ω μ (Φ j.castSucc))
    (hParam:∀h,(actualParameters q L (μ h) j (Φ j.castSucc h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) j (Φ j.castSucc h) t).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
        inverseTuple (actualParameters q L (μ h) j (Φ j.castSucc h) t))
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy CphaseLower Ccompare μ n Φ G)
    (hCommon:CommonProjectionData Csh Cph q L T κ Λ τStar Cy strength μ n Φ G)
    (hShapePatch:CoarseShapePatchData q L T κ Λ R M C τStar Cy Caction (fun _=>N) strength μ n Φ G)
    (hPhasePatch:CoarsePhasePatchData q L T κ Λ R M C τStar Cy Cpatch (fun _=>N) strength μ n Φ G)
    (hPoint:PointRemainderData q L T κ Λ R M C (1/2) τStar (fun _=>N) strength μ j (G j))
    (hClock:∀k:Fin n,t/Scales.tau q L k≤τStar):
    SelectedObservedCoarseSlopeHelper.ObservedSlopeData q L t tinObs sObs Ccentral CqShape CqPhase Clinear j n N Ω μ (Φ j.castSucc) ∧
    HierarchyQuietSelectedCoarseSlopeC1.ObservedPhysicalSlopeData q L t tinObs sObs Ccentral CqShape CqPhase Clinear j n N Ω μ (Φ j.castSucc) ∧
    (let path:=fun h z=>actualParameters q L (μ h) j (Φ j.castSucc h) (time tinObs (Scales.tau q L n) z)
      let paid:=paidBudget q L κ Λ t R M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear n N j μ Φ G
      ‖deriv (fun z=>path 1 z-path 0 z) sObs‖≤paid ∧ ∀ε>0,∀ᶠh:ℝ in 𝓝[>] 0,
        (‖path 1 (sObs+h)-path 0 (sObs+h)‖-‖path 1 sObs-path 0 sObs‖)/h<paid+ε):=by
  have hBase:=HierarchyQuietSelectedCoarseSlopeC1.observed_physical_slope_at hStatic j Ω μ ht hObs (Φ j.castSucc)
    hGiven hPhase hFull hParam (G j) (hClock j) hPoint
  refine ⟨hBase.1,hBase.2,?_⟩
  dsimp only
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let τn:=Scales.tau q L n
  let rho:=τn/τ
  let p:=fun h=>actualParameters q L (μ h) j (Φ j.castSucc h) t
  let b:=fun h k i=>center (μ h k i t)
  let cp:=fun h=>SourceRigidResidual.mean (b h j)
  let y:=fun h i=>center (density d 1 (μ h j i t))
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let yc:=fun h i=>y h i-m h
  let Yn:=fun h=>normalizedPosition q L b h j
  let A:=τn*Scales.h L^Scales.beta q
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  let K:=Ccentral+3*Clinear+(33/256)*(CqShape+CqPhase)
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let V:=HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let Uc:=fun h=>HierarchyCommonObserverRemoteSplit.commonLower q L n j strength (μ h) t
  let Un:=fun h=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ h k i t) n
  let Uu:=fun h=>HierarchyNormalizedRemoteSplit.upper q L N n strength (μ h) t
  let F:=fun U:Fin 2→Plane→Plane=>fun h z=>(τn/d) • (U h (cp h+d • z)-U h (cp h))
  let group:=fun U:Fin 2→Plane→Plane=>
    ‖SourceShapeProjection.projected (p 1) (U 1)-SourceShapeProjection.projected (p 0) (U 0)‖+
    |SourcePhaseProjection.projected (p 1) (U 1)-SourcePhaseProjection.projected (p 0) (U 0)|+
    ‖SourceOffsetProjection.projected (yc 1) (U 1)-SourceOffsetProjection.projected (yc 0) (U 0)‖
  let bp:=fun h i u=>center (μ h j i u)
  let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L N j i strength (fun k l=>μ h k l u)
  let remote:=fun h u=>HierarchyExteriorFiniteGradient.field q L N j strength (fun k l=>μ h k l u)
  let point:=fun h i u=>∑l∈Finset.univ.erase i,(Scales.Gamma q L j*strength l) • kernel (bp h i u-bp h l u)
  let r:=fun h i=>(∫x:Plane,μ h j i t x • Vp h i t x)-(remote h t (bp h i t)+point h i t)
  let eObs:=fun h i=>(τn/d) • r h i
  let patch:=‖HierarchySourceShapeResidualC1.patch (p 1) (eObs 1)-HierarchySourceShapeResidualC1.patch (p 0) (eObs 0)‖+
    |HierarchySourcePhaseResidualC1.patch (p 1) (eObs 1)-HierarchySourcePhaseResidualC1.patch (p 0) (eObs 0)|+
    ‖SourceOffsetProjection.Loff (eObs 1-eObs 0)‖
  let Ai:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i) (bp 0 i) (bp 1 i) t
  let Cabs:=4*HierarchyCentroidAverage.hessianConstant (1/2)+256/(1/2:ℝ)^3
  let cost:=(4*C*M+3244032+2359296*Cy+Cabs)*rho*(Scales.eta q L j)^2*E+
    C*τn*(Scales.eta q L j)^4*(∑i:Fin 4,Ai i)
  let ω:=fun h k=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L k*strength i) (fun i=>μ h k i t)
  let I:=fun h k=>∫w:Plane,ω h k w • w
  let B:=fun h k=>‖GeneralPairs.d₁ (b h k)‖*(‖GeneralPairs.m₁ (b h k)-SourceRigidResidual.mean (b h k)‖+‖GeneralPairs.d₁ (b h k)‖)+
    ‖GeneralPairs.d₂ (b h k)‖*(‖GeneralPairs.m₂ (b h k)-SourceRigidResidual.mean (b h k)‖+‖GeneralPairs.d₂ (b h k)‖)+
    ∑i:Fin 4,variance (μ h k i t)
  let J:=Finset.Ico (n+1) (N+1)
  let tail:=fun h=>16*(τn/(Scales.R L n)^3)*(∑k∈J,‖I h k‖)+
    96*(τn/(Scales.R L n)^4)*(∑k∈J,Scales.Gamma q L k*B h k)
  let Bphys:=rho*K*‖p 1-p 0‖+group (F Uc)+group (F Un)+group (F Uu)+patch
  have hNthCap:SelectedNthMeanBallGradientHelper.NthProjectionCapability Cs Cp Cc:=
    SelectedNthMeanBallGradientHelper.nth_given_static hCs hCp hCc hStaticNth
  have hNth:=hNthCap (κ:=κ) (Λ:=Λ) hq hL hScale hδ hδmax j (fun _=>hnN) hflow μ μ₀ htr h1 hTop hpos hmass
    t htH Z hcarrier hBall Φ G hParam
  have hUpper:=SelectedUpperMeanBallGradientHelper.upper_projections_at (κ:=κ) (Λ:=Λ) hCs.le hCp.le (zero_le_one.trans hCc)
    hStaticNth hq hL hScale hδ.le hδmax j (fun _=>hnN) hflow μ μ₀ htr h1 hTop hpos hmass
    t htH Z hcarrier hBall Φ G hParam
  have hMom:=hUpper.1
  have hMean:=hUpper.2.1
  have hY (h:Fin 2):yc h=Yn h:=by
    funext i
    change center (density d 1 (μ h j i t))-m h=d⁻¹ • (b h j i-cp h)
    have hi:center (density d 1 (μ h j i t))=d⁻¹ • b h j i:=(hMom h i).2.2
    have hm:m h=d⁻¹ • cp h:=hMean h
    rw [hi,hm,smul_sub]
  have hP:‖p 1-p 0‖≤E:=SelectedNthMeanBallGradientHelper.parameters_le_maximum μ Φ G t j
  have hK:0≤K:=by dsimp only [K];positivity
  have hRho:0≤rho:=div_nonneg (Scales.tau_pos q L n).le (Scales.tau_pos q L j).le
  have hInternal:rho*K*‖p 1-p 0‖≤rho*K*E:=
    mul_le_mul_of_nonneg_left hP (mul_nonneg hRho hK)
  have hCommonPaid:group (F Uc)≤
      ((Csh+Cph)*(32+135168*(6+4*Cy))+64*Cy+540672*(6+4*Cy))*A*E:=by
    have hh:=common_group_at μ Φ G hCommon j t ⟨ht.1.le,ht.2.le⟩ hClock
    dsimp only [group]
    rw [hY 1,hY 0]
    exact hh
  have hNthPaid:group (F Un)≤(320*(Cs+Cp)+128*Cc+1024)*A*E+
      (16*(Cs+Cp)+64)*Scales.positionRatio q L n^3*Q+
      (1408*(Cs+Cp)+5632)*(Scales.eta q L n)^2*V:=by
    exact (add_le_add (add_le_add hNth.2.2.2.2.2.2.1 hNth.2.2.2.2.2.2.2.1)
      hNth.2.2.2.2.2.2.2.2).trans_eq (by ring)
  have hUpperPaid:group (F Uu)≤64*(Cs+Cp+2*Cc)*A*E+(Cs+Cp+4)*(tail 0+tail 1):=
    hUpper.2.2.2.2.2.2.2.2.2
  have hPatchPaid:patch≤(Caction+Cpatch+2)*cost:=patch_group_at hCy hM hC μ Φ G hActual
    hShapePatch hPhasePatch j hPoint t ⟨ht.1.le,ht.2.le⟩ hClock
  have hPay:Bphys≤paidBudget q L κ Λ t R M C Cy Csh Cph Caction Cpatch Cs Cp Cc
      Ccentral CqShape CqPhase Clinear n N j μ Φ G:=by
    exact (add_le_add (add_le_add (add_le_add (add_le_add hInternal hCommonPaid) hNthPaid) hUpperPaid)
      hPatchPaid).trans_eq (sum_payments_scalar_identity (rho*K*E)
        ((Csh+Cph)*(32+135168*(6+4*Cy))+64*Cy+540672*(6+4*Cy))
        (320*(Cs+Cp)+128*Cc+1024) (64*(Cs+Cp+2*Cc)) A E
        ((16*(Cs+Cp)+64)*Scales.positionRatio q L n^3*Q)
        ((1408*(Cs+Cp)+5632)*(Scales.eta q L n)^2*V)
        ((Cs+Cp+4)*(tail 0+tail 1)) ((Caction+Cpatch+2)*cost))
  -- The retained native packet identifies its actual parameters and normalized positions.
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h j)
  let yn:=fun h i=>centers (ν h) i (t/τ)
  let γ:=fun h=>CenteredChart.axesCLM (yn h)
  let pn:Fin 2→Parameters:=fun h=>
    ((Intrinsic.A (γ h).1.1 (γ h).1.2,ActualSaddle.U (γ h).1.1 (γ h).1.2,
      ActualSaddle.V (γ h).1.1 (γ h).1.2),(Φ j.castSucc h (time 0 τ (t/τ)),(γ h).2))
  let ycn:=fun h i=>yn h i-Vortex.centroid (yn h 0) (yn h 1) (yn h 2) (yn h 3)
  have hpn (h:Fin 2):pn h=p h:=hPhase.1 h
  have hTime:time 0 τ (t/τ)=t:=by rw [time,zero_add,mul_div_cancel₀ _ (Scales.tau_pos q L j).ne']
  have hyn (h:Fin 2):ycn h=yc h:=by
    funext i
    dsimp only [ycn,yn,ν,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers]
    rw [hTime]
  let BnativePhysical:=rho*K*‖p 1-p 0‖+
    (‖SourceShapeProjection.projected (pn 1) (F Uc 1)-SourceShapeProjection.projected (pn 0) (F Uc 0)‖+
      |SourcePhaseProjection.projected (pn 1) (F Uc 1)-SourcePhaseProjection.projected (pn 0) (F Uc 0)|+
      ‖SourceOffsetProjection.projected (ycn 1) (F Uc 1)-SourceOffsetProjection.projected (ycn 0) (F Uc 0)‖)+
    (‖SourceShapeProjection.projected (pn 1) (F Un 1)-SourceShapeProjection.projected (pn 0) (F Un 0)‖+
      |SourcePhaseProjection.projected (pn 1) (F Un 1)-SourcePhaseProjection.projected (pn 0) (F Un 0)|+
      ‖SourceOffsetProjection.projected (ycn 1) (F Un 1)-SourceOffsetProjection.projected (ycn 0) (F Un 0)‖)+
    (‖SourceShapeProjection.projected (pn 1) (F Uu 1)-SourceShapeProjection.projected (pn 0) (F Uu 0)‖+
      |SourcePhaseProjection.projected (pn 1) (F Uu 1)-SourcePhaseProjection.projected (pn 0) (F Uu 0)|+
      ‖SourceOffsetProjection.projected (ycn 1) (F Uu 1)-SourceOffsetProjection.projected (ycn 0) (F Uu 0)‖)+
    (‖HierarchySourceShapeResidualC1.patch (pn 1) (eObs 1)-HierarchySourceShapeResidualC1.patch (pn 0) (eObs 0)‖+
      |HierarchySourcePhaseResidualC1.patch (pn 1) (eObs 1)-HierarchySourcePhaseResidualC1.patch (pn 0) (eObs 0)|+
      ‖SourceOffsetProjection.Loff (eObs 1-eObs 0)‖)
  have hBudget:BnativePhysical=Bphys:=by dsimp only [BnativePhysical];rw [hpn 1,hpn 0,hyn 1,hyn 0]
  let path:=fun h z=>actualParameters q L (μ h) j (Φ j.castSucc h) (time tinObs τn z)
  have hDeriv:‖deriv (fun z=>path 1 z-path 0 z) sObs‖≤BnativePhysical:=hBase.2.2.2.2.2.1
  have hSlope:∀ε>0,∀ᶠh:ℝ in 𝓝[>] 0,
      (‖path 1 (sObs+h)-path 0 (sObs+h)‖-‖path 1 sObs-path 0 sObs‖)/h<BnativePhysical+ε:=hBase.2.2.2.2.2.2
  rw [hBudget] at hDeriv hSlope
  refine ⟨hDeriv.trans hPay,?_⟩
  intro ε hε
  filter_upwards [hSlope ε hε] with h hh
  exact hh.trans_le (add_le_add hPay le_rfl)

end EulerLean.Patch.SelectedFullyPaidCoarseSlopeHelper

namespace EulerLean.Patch.SelectedFullyPaidCoarseSlopeHelper
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex FullChartSmooth ConfigurationField
open CanonicalSpatialRescaling SourceNormalizationJetsC1 TransportMoment ClusterCorrectedTransport
open HierarchyAlignedPositions HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCoarseComparisonC1
open HierarchyMatchedLowerPointRemainderC1 WeightedWienerSpace CircularMultiplier
open scoped ENNReal Topology

def gradientControl (q L κ Λ t Cy Cfine:ℝ) (n N:ℕ) (j:Fin n)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):ℝ:=
  let τn:=Scales.tau q L n
  let η:=Scales.eta q L j
  let rho:=τn/Scales.tau q L j
  let An:=τn*Scales.h L^Scales.beta q
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  let Lj:=(542720+2048*Cy)*An+(6144*Cy+3244032*η^2)*rho
  let V:=HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let b:=fun h m i=>center (μ h m i t)
  let c:=fun h m=>SourceRigidResidual.mean (b h m)
  let ω:=fun h m=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L m*strength i) (fun i=>μ h m i t)
  let I:=fun h m=>∫y:Plane,ω h m y • y
  let B:=fun h m=>‖GeneralPairs.d₁ (b h m)‖*(‖GeneralPairs.m₁ (b h m)-c h m‖+‖GeneralPairs.d₁ (b h m)‖)+
    ‖GeneralPairs.d₂ (b h m)‖*(‖GeneralPairs.m₂ (b h m)-c h m‖+‖GeneralPairs.d₂ (b h m)‖)+
    ∑i:Fin 4,variance (μ h m i t)
  let J:=Finset.Ico (n+1) (N+1)
  let tail:=fun h=>16*(τn/(Scales.R L n)^3)*(∑m∈J,‖I h m‖)+
    96*(τn/(Scales.R L n)^4)*(∑m∈J,Scales.Gamma q L m*B h m)
  let deltaN:=actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
    actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t
  (4*Lj+1024*(1+Cy)*An)*E+256*Cfine*Scales.positionRatio q L n^3*‖deltaN‖+
    5632*(Scales.eta q L n)^2*V+4*(tail 0+tail 1)

def gradientBudget (q L κ Λ t M C Cy Csh Cph Caction Cpatch Cs Cp Cc
    Ccentral CqShape CqPhase Clinear Cfine:ℝ) (n N:ℕ) (j:Fin n)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):ℝ:=
  let A:=Scales.tau q L n*Scales.h L^Scales.beta q
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  let rho:=Scales.tau q L n/Scales.tau q L j
  let K:=Ccentral+3*Clinear+(33/256)*(CqShape+CqPhase)
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let V:=HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let b:=fun h m i=>center (μ h m i t)
  let c:=fun h m=>SourceRigidResidual.mean (b h m)
  let ω:=fun h m=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L m*strength i) (fun i=>μ h m i t)
  let I:=fun h m=>∫y:Plane,ω h m y • y
  let B:=fun h m=>‖GeneralPairs.d₁ (b h m)‖*(‖GeneralPairs.m₁ (b h m)-c h m‖+‖GeneralPairs.d₁ (b h m)‖)+
    ‖GeneralPairs.d₂ (b h m)‖*(‖GeneralPairs.m₂ (b h m)-c h m‖+‖GeneralPairs.d₂ (b h m)‖)+
    ∑i:Fin 4,variance (μ h m i t)
  let J:=Finset.Ico (n+1) (N+1)
  let tail:=fun h=>16*(Scales.tau q L n/(Scales.R L n)^3)*(∑m∈J,‖I h m‖)+
    96*(Scales.tau q L n/(Scales.R L n)^4)*(∑m∈J,Scales.Gamma q L m*B h m)
  let Cabs:=4*HierarchyCentroidAverage.hessianConstant (1/2)+256/(1/2:ℝ)^3
  let cost:=(4*C*M+3244032+2359296*Cy+Cabs)*rho*(Scales.eta q L j)^2*E+
    C*(Scales.eta q L j)^4*gradientControl q L κ Λ t Cy Cfine n N j μ Φ G
  let common:=(Csh+Cph)*(32+135168*(6+4*Cy))+64*Cy+540672*(6+4*Cy)
  let nth:=320*(Cs+Cp)+128*Cc+1024
  let upper:=64*(Cs+Cp+2*Cc)
  rho*K*E+(common+nth+upper)*A*E+
    (16*(Cs+Cp)+64)*Scales.positionRatio q L n^3*Q+
    (1408*(Cs+Cp)+5632)*(Scales.eta q L n)^2*V+
    (Cs+Cp+4)*(tail 0+tail 1)+(Caction+Cpatch+2)*cost

private theorem gradient_budget_le
    {q L T κ Λ t M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear Cfine τStar:ℝ}
    {n N:ℕ} (hC:0≤C) (hAction:0≤Caction) (hPatch:0≤Cpatch)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hGradient:PaidFullGradientCoordinateData q L T κ Λ τStar Cy Cfine (fun _=>N) μ n Φ G)
    (j:Fin n) (ht:t∈Icc (0:ℝ) T) (hClock:∀k:Fin n,t/Scales.tau q L k≤τStar):
    paidBudget q L κ Λ t (1/8) M C Cy Csh Cph Caction Cpatch Cs Cp Cc
      Ccentral CqShape CqPhase Clinear n N j μ Φ G≤
    gradientBudget q L κ Λ t M C Cy Csh Cph Caction Cpatch Cs Cp Cc
      Ccentral CqShape CqPhase Clinear Cfine n N j μ Φ G:=by
  let d:=Scales.d q L j
  let τn:=Scales.tau q L n
  let bp:=fun h i u=>center (μ h j i u)
  let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L N j i strength (fun k l=>μ h k l u)
  let Ai:=fun i=>TranslatedGradientDifference.norm (d*(1/8)) (Vp 0 i) (Vp 1 i) (bp 0 i) (bp 1 i) t
  let Hj:=gradientControl q L κ Λ t Cy Cfine n N j μ Φ G
  have hRadius:((1/2:ℝ)/4)=1/8:=by norm_num
  have hGrad:τn*(∑i:Fin 4,Ai i)≤Hj:=by
    have hh:=(hGradient j t ht hClock).2
    simpa only [hRadius,Hj,τn,Ai,Vp,bp,d,gradientControl,SourceRigidResidual.mean] using hh
  let coeff:=(Caction+Cpatch+2)*C*(Scales.eta q L j)^4
  have hCoeff:0≤coeff:=by dsimp only [coeff];positivity
  let old:=paidBudget q L κ Λ t (1/8) M C Cy Csh Cph Caction Cpatch Cs Cp Cc
    Ccentral CqShape CqPhase Clinear n N j μ Φ G
  have hh:old≤old+coeff*(Hj-τn*(∑i:Fin 4,Ai i)):=
    le_add_of_nonneg_right (mul_nonneg hCoeff (sub_nonneg.mpr hGrad))
  let A:=τn*Scales.h L^Scales.beta q
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  let rho:=τn/Scales.tau q L j
  let K:=Ccentral+3*Clinear+(33/256)*(CqShape+CqPhase)
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let V:=HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let b:=fun h m i=>center (μ h m i t)
  let c:=fun h m=>SourceRigidResidual.mean (b h m)
  let ω:=fun h m=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L m*strength i) (fun i=>μ h m i t)
  let I:=fun h m=>∫y:Plane,ω h m y • y
  let B:=fun h m=>‖GeneralPairs.d₁ (b h m)‖*(‖GeneralPairs.m₁ (b h m)-c h m‖+‖GeneralPairs.d₁ (b h m)‖)+
    ‖GeneralPairs.d₂ (b h m)‖*(‖GeneralPairs.m₂ (b h m)-c h m‖+‖GeneralPairs.d₂ (b h m)‖)+
    ∑i:Fin 4,variance (μ h m i t)
  let J:=Finset.Ico (n+1) (N+1)
  let tail:=fun h=>16*(τn/(Scales.R L n)^3)*(∑m∈J,‖I h m‖)+
    96*(τn/(Scales.R L n)^4)*(∑m∈J,Scales.Gamma q L m*B h m)
  let Cabs:=4*HierarchyCentroidAverage.hessianConstant (1/2)+256/(1/2:ℝ)^3
  let cost:=(4*C*M+3244032+2359296*Cy+Cabs)*rho*(Scales.eta q L j)^2*E
  let common:=(Csh+Cph)*(32+135168*(6+4*Cy))+64*Cy+540672*(6+4*Cy)
  let nth:=320*(Cs+Cp)+128*Cc+1024
  let upper:=64*(Cs+Cp+2*Cc)
  let shared:=rho*K*E+(common+nth+upper)*A*E+
    (16*(Cs+Cp)+64)*Scales.positionRatio q L n^3*Q+
    (1408*(Cs+Cp)+5632)*(Scales.eta q L n)^2*V+(Cs+Cp+4)*(tail 0+tail 1)
  exact hh.trans_eq (replace_gradient_scalar_identity shared (Caction+Cpatch+2) cost
    ((Scales.eta q L j)^4) C τn (∑i:Fin 4,Ai i) Hj)

end EulerLean.Patch.SelectedFullyPaidCoarseSlopeHelper

namespace EulerLean.Patch.SelectedFullyPaidCoarseSlopeHelper
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex FullChartSmooth ConfigurationField
open CanonicalSpatialRescaling SourceNormalizationJetsC1 TransportMoment ClusterCorrectedTransport
open HierarchyAlignedPositions HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCoarseComparisonC1
open HierarchyMatchedLowerPointRemainderC1 WeightedWienerSpace CircularMultiplier
open scoped ENNReal Topology

private theorem fully_gradient_paid_at
    {Cs Cp Cc:ℝ} (hCs:0<Cs) (hCp:0<Cp) (hCc:1≤Cc)
    (hStaticNth:SelectedNthMeanBallGradientHelper.NthStaticBounds Cs Cp Cc)
    {q L δ T t tinObs sObs Cphase Cres Cquad Clinear Cscaled Cevt rQuiet CpatchQ Ccentral CqShape CqPhase Cfine:ℝ}
    (hStatic:CoarseFullRhsNormCapability Ccentral CqShape CqPhase)
    (hCcentral:0≤Ccentral) (hClinear:0≤Clinear) (hCqShape:0≤CqShape) (hCqPhase:0≤CqPhase)
    {κ Λ M C τStar Cy CphaseLower Ccompare Csh Cph Caction Cpatch:ℝ}
    (hCy:0≤Cy) (hM:0≤M) (hC:0≤C) (hAction:0≤Caction) (hPatch:0≤Cpatch)
    (hq:3≤q) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:0<δ) (hδmax:δ≤1/64) {n N:ℕ} (j:Fin n) (hnN:n≤N)
    {H:Fin 2→ℝ} (Ω:Fin 2→ℝ→Plane→ℝ) {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h) (fun s=>canonicalVelocity (Ω h s)) (X h) (Y h))
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h m,m≤N→∀i,Flow.ExactTransportOn (H h) (μ h m i) (μ₀ h m i) (X h))
    (h1:∀h m,m≤N→∀i,MemLp (μ₀ h m i) 1 volume)
    (hTop:∀h m,m≤N→∀i,MemLp (μ₀ h m i) ⊤ volume)
    (hpos:∀h m,m≤N→∀i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ h m i y)
    (hmass:∀h m,m≤N→∀i,(∫y:Plane,μ₀ h m i y)=1)
    (ht:t∈Ioo (0:ℝ) T) (htH:∀h,t∈Icc (0:ℝ) (H h))
    (hObs:time tinObs (Scales.tau q L n) sObs=t) (Z:Fin 2→Plane)
    (hcarrier:∀h m,m≤N→∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)→μ h m i t y=0)
    (hBall:2*Scales.d q L j≤δ*Scales.R L j)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hGiven:GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j)
      Cphase Cres Cquad Clinear Cscaled Cevt rQuiet CpatchQ j N Ω μ (Φ j.castSucc))
    (hPhase:ObservedPhaseData q L T t tinObs sObs Clinear Cquad Cres j n N Ω μ (Φ j.castSucc))
    (hFull:ObservedFullData q L t tinObs sObs j n N Ω μ (Φ j.castSucc))
    (hParam:∀h,(actualParameters q L (μ h) j (Φ j.castSucc h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) j (Φ j.castSucc h) t).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
        inverseTuple (actualParameters q L (μ h) j (Φ j.castSucc h) t))
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy CphaseLower Ccompare μ n Φ G)
    (hCommon:CommonProjectionData Csh Cph q L T κ Λ τStar Cy strength μ n Φ G)
    (hShapePatch:CoarseShapePatchData q L T κ Λ (1/8) M C τStar Cy Caction (fun _=>N) strength μ n Φ G)
    (hPhasePatch:CoarsePhasePatchData q L T κ Λ (1/8) M C τStar Cy Cpatch (fun _=>N) strength μ n Φ G)
    (hPoint:PointRemainderData q L T κ Λ (1/8) M C (1/2) τStar (fun _=>N) strength μ j (G j))
    (hGradient:PaidFullGradientCoordinateData q L T κ Λ τStar Cy Cfine (fun _=>N) μ n Φ G)
    (hClock:∀k:Fin n,t/Scales.tau q L k≤τStar):
    (SelectedObservedCoarseSlopeHelper.ObservedSlopeData q L t tinObs sObs Ccentral CqShape CqPhase Clinear j n N Ω μ (Φ j.castSucc) ∧
    HierarchyQuietSelectedCoarseSlopeC1.ObservedPhysicalSlopeData q L t tinObs sObs Ccentral CqShape CqPhase Clinear j n N Ω μ (Φ j.castSucc) ∧
    (let path:=fun h z=>actualParameters q L (μ h) j (Φ j.castSucc h) (time tinObs (Scales.tau q L n) z)
      let paid:=paidBudget q L κ Λ t (1/8) M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear n N j μ Φ G
      ‖deriv (fun z=>path 1 z-path 0 z) sObs‖≤paid ∧ ∀ε>0,∀ᶠh:ℝ in 𝓝[>] 0,
        (‖path 1 (sObs+h)-path 0 (sObs+h)‖-‖path 1 sObs-path 0 sObs‖)/h<paid+ε)) ∧
    (let path:=fun h z=>actualParameters q L (μ h) j (Φ j.castSucc h) (time tinObs (Scales.tau q L n) z)
      let paid:=gradientBudget q L κ Λ t M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear Cfine n N j μ Φ G
      ‖deriv (fun z=>path 1 z-path 0 z) sObs‖≤paid ∧ ∀ε>0,∀ᶠh:ℝ in 𝓝[>] 0,
        (‖path 1 (sObs+h)-path 0 (sObs+h)‖-‖path 1 sObs-path 0 sObs‖)/h<paid+ε):=by
  have hOld:=fully_paid_at hCs hCp hCc hStaticNth hStatic hCcentral hClinear hCqShape hCqPhase
    hCy hM hC hq hL hScale hδ hδmax j hnN Ω hflow μ μ₀ htr h1 hTop hpos hmass ht htH hObs
    Z hcarrier hBall Φ G hGiven hPhase hFull hParam hActual hCommon hShapePatch hPhasePatch hPoint hClock
  have hPay:paidBudget q L κ Λ t (1/8) M C Cy Csh Cph Caction Cpatch Cs Cp Cc
      Ccentral CqShape CqPhase Clinear n N j μ Φ G≤
      gradientBudget q L κ Λ t M C Cy Csh Cph Caction Cpatch Cs Cp Cc
        Ccentral CqShape CqPhase Clinear Cfine n N j μ Φ G:=
    gradient_budget_le hC hAction hPatch μ Φ G hGradient j ⟨ht.1.le,ht.2.le⟩ hClock
  refine ⟨hOld,hOld.2.2.1.trans hPay,?_⟩
  intro ε hε
  filter_upwards [hOld.2.2.2 ε hε] with h hh
  exact hh.trans_le (add_le_add hPay le_rfl)

end EulerLean.Patch.SelectedFullyPaidCoarseSlopeHelper

namespace EulerLean.Patch.SelectedNthMeanBallGradientHelper
open Set MeasureTheory Euler Vortex FullChartSmooth CorrectedEnergyStatic CanonicalSpatialRescaling
open HierarchyQuietSelectedLowerCoordinateC1
open scoped ENNReal

private theorem fine_configuration_given_static {Cs Cp Cc:ℝ}
    (hStatic:NthStaticBounds Cs Cp Cc):
    ∀(q L:ℝ)(n:ℕ)(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
      (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)(t:ℝ),
    let d:=Scales.d q L n
    let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
    (∀h,(∀i,Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
        Integrable (fun x:Plane=>density d 1 (μ h n i t) x • x) volume ∧
        center (density d 1 (μ h n i t))=d⁻¹ • center (μ h n i t)) ∧
      (p h).1∈smallSaddleBox ∧ ‖(p h).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density d 1 (μ h n i t)))=
        inverseTuple (p h))→
    let b:=fun h k i=>center (μ h k i t)
    let c:=fun h=>HierarchyAlignedPositions.center b h n
    let y:=fun h i=>center (density d 1 (μ h n i t))
    let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
    let Y:=fun h=>HierarchyAlignedPositions.normalizedPosition q L b h n
    let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n
      (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
    (∀h i,Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h n i t) x • x) volume ∧
      y h i=d⁻¹ • b h n i) ∧
    (∀h,m h=d⁻¹ • c h) ∧
    (∀h,Y h=inverseConfiguration (p h)) ∧
    Q=(∑i:Fin 4,‖Y 0 i-Y 1 i‖) ∧
    Q=(∑i:Fin 4,‖inverseConfiguration (p 1) i-inverseConfiguration (p 0) i‖) ∧
    (∀i:Fin 4,‖Y 0 i-Y 1 i‖≤Cc*‖p 1-p 0‖) ∧
    Q≤4*Cc*‖p 1-p 0‖ :=by
  have hConfig:=hStatic.2.2
  intro q L n μ Φ t
  dsimp only
  let d:=Scales.d q L n
  let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  intro hParam
  let b:=fun h k i=>center (μ h k i t)
  let c:=fun h=>HierarchyAlignedPositions.center b h n
  let y:=fun h i=>center (density d 1 (μ h n i t))
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let Y:=fun h=>HierarchyAlignedPositions.normalizedPosition q L b h n
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n
    (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  -- BOTH actual first rows precede unsigned-mean scaling and reconstruction.
  have hMom (h:Fin 2) (i:Fin 4):Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h n i t) x • x) volume ∧
      y h i=d⁻¹ • b h n i:=(hParam h).1 i
  have hMean (h:Fin 2):m h=d⁻¹ • c h:=by
    dsimp only [m,c,HierarchyAlignedPositions.center,SourceRigidResidual.mean]
    rw [(hMom h 0).2.2,(hMom h 1).2.2,(hMom h 2).2.2,(hMom h 3).2.2]
    simp only [Vortex.centroid,←smul_add,smul_div_assoc]
  have hY (h:Fin 2):Y h=inverseConfiguration (p h):=by
    have hRec:=OffsetErrors.configuration_reconstruction (y h)
    rw [(hParam h).2.2.2] at hRec
    change (fun i=>m h+inverseConfiguration (p h) i)=y h at hRec
    funext i
    change d⁻¹ • (b h n i-c h)=inverseConfiguration (p h) i
    rw [smul_sub,←(hMom h i).2.2,←hMean h,←congrFun hRec i,add_sub_cancel_left]
  have hPhysicalMean (h:Fin 2):HierarchyNthSourceGradientClock.mean (fun i=>μ h n i t)=c h:=by
    simp only [HierarchyNthSourceGradientClock.mean,c,HierarchyAlignedPositions.center,
      SourceRigidResidual.mean,Vortex.centroid,Fin.sum_univ_four,
      Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,b]
    exact inv_mul_eq_div _ _
  have hQ:Q=∑i:Fin 4,‖Y 0 i-Y 1 i‖:=by
    simp only [Q,HierarchyNthSourceGradientClock.shapeDifference,hPhysicalMean]
    change (∑i:Fin 4,‖(b 0 n i-c 0)-(b 1 n i-c 1)‖)/d=∑i:Fin 4,‖Y 0 i-Y 1 i‖
    simp only [Y,HierarchyAlignedPositions.normalizedPosition,←smul_sub,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Scales.d_pos q L n).le),←Finset.mul_sum]
    exact (inv_mul_eq_div _ _).symm
  have hQInv:Q=∑i:Fin 4,‖inverseConfiguration (p 1) i-inverseConfiguration (p 0) i‖:=by
    rw [hQ,hY 0,hY 1]
    exact Finset.sum_congr rfl (fun i _=>norm_sub_rev _ _)
  have hConfig:‖inverseConfiguration (p 1)-inverseConfiguration (p 0)‖≤Cc*‖p 1-p 0‖:=
    hConfig (p 1) (p 0) (hParam 1).2.1 (hParam 0).2.1
      (hParam 1).2.2.1 (hParam 0).2.2.1
  have hEach (i:Fin 4):‖Y 0 i-Y 1 i‖≤Cc*‖p 1-p 0‖:=by
    rw [hY 0,hY 1,norm_sub_rev]
    exact (norm_le_pi_norm (inverseConfiguration (p 1)-inverseConfiguration (p 0)) i).trans hConfig
  refine ⟨hMom,hMean,hY,hQ,hQInv,hEach,?_⟩
  calc
    Q=∑i:Fin 4,‖Y 0 i-Y 1 i‖:=hQ
    _≤∑i:Fin 4,Cc*‖p 1-p 0‖:=Finset.sum_le_sum (fun i _=>hEach i)
    _=4*Cc*‖p 1-p 0‖:=by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_assoc]


end EulerLean.Patch.SelectedNthMeanBallGradientHelper

namespace EulerLean.Patch.HierarchyQuietSelectedCoarseSlopeC1
open Set MeasureTheory Euler Vortex FullChartSmooth
open HierarchyQuietSelectedTriggeredInitializationC1

/-- The actual selected numerical margin supplies the whole observing ball. -/
private theorem mean_ball_margin {q L B ε δ rn ηQuiet Cvar:ℝ}
    (degrees:Finset ℕ) (hδ:0≤δ)
    (hNumeric:QuietNumericalData q L B ε δ rn ηQuiet Cvar degrees) (k:ℕ):
    2*Scales.d q L k≤δ*Scales.R L k:=by
  have hm:=hNumeric.2.2.2.2.2.2.2.2.2.2.1 k
  have ha:0≤Scales.a q L k:=(Scales.a_pos q L k).le
  have hr:0≤δ*Scales.R L k:=mul_nonneg hδ (Scales.R_pos L k).le
  linarith only [hm,ha,hr]

/-- New universal constants, independent of every selected family and phase. -/
private theorem exists_projection_static:
    ∃Cs:ℝ,0<Cs ∧ ∃Cp:ℝ,0<Cp ∧ ∃Cc:ℝ,1≤Cc ∧
      SelectedNthMeanBallGradientHelper.NthStaticBounds Cs Cp Cc:=by
  obtain ⟨Cs,hCs,hShape⟩:=SourceShapeProjection.exists_bound
  obtain ⟨Cp,hCp,hPhase⟩:=SourcePhaseProjection.exists_bound
  obtain ⟨Cc,hCc,hConfig⟩:=SourceConfigurationDifference.exists_bound
  exact ⟨Cs,hCs,Cp,hCp,Cc,hCc,⟨hShape,hPhase,hConfig⟩⟩

end EulerLean.Patch.HierarchyQuietSelectedCoarseSlopeC1

namespace EulerLean.Patch.HierarchyQuietSelectedCoarseSlopeC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport CorrectedEnergyStatic
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open QuietHierarchyEulerParameterFamily HierarchyQuietSelectedGlobalPhaseC1
open HierarchyQuietSelectedGlobalPhaseResidualC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedNeutralUpperC1
open HierarchyQuietSelectedAngularPatchC1
open ReceiverShootingPhaseInterval (cw CW)
open scoped ENNReal Topology


open WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedCoefficientPathsC1
open HierarchyQuietSelectedCurrentConcentrationC1

open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open HierarchyMatchedLowerObserverIncrementC1 HierarchyMatchedLowerMeanIncrementC1
open HierarchyMatchedLowerMeanPointC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerMeanShapeCorrectionC1 HierarchyMatchedLowerMeanShapeSumC1
open HierarchyMatchedLowerMeanPointRemainderC1 HierarchyMatchedLowerReducedMeanDifferenceC1
open HierarchyMatchedLowerMeanPointGroupC1 HierarchyMatchedLowerMeanRemainderWeightsC1
open HierarchyMatchedLowerFullGradientCouplingC1 HierarchyMatchedLowerNeutralTailCouplingC1
open HierarchyMatchedLowerCenteredFieldC1 HierarchyMatchedLowerGraphCouplingC1 Vortex
open scoped ENNReal Topology

open HierarchyMatchedLowerCenteredPositionC1
open HierarchyMatchedLowerAlignedCenterC1

open HierarchyMatchedLowerPhaseProjectionC1 ConfigurationField

open HierarchyMatchedLowerPhaseProjectionC1 HierarchyMatchedLowerPhasePatchC1

open HierarchyMatchedLowerCoordinateComparisonC1 HierarchyMatchedLowerCoordinatePhaseC1


open HierarchyQuietSelectedLowerCoordinateC1

open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedLowerGraphSlopeC1
open HierarchySourceCurrentWeightedDefectC1
open MaterialStreamHessian FullChartSmooth HierarchyNormalizedRemoteSplit SourceQuadraticShapeDifference

open HierarchyQuietSelectedCurrentPatchC1

open HierarchyQuietSelectedStableRateC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedLowerGraphSlopeC1
open WeightedWienerSpace CircularMultiplier
open QuietHierarchyEulerParameterFamily CanonicalSpatialRescaling ClusterCorrectedTransport
open Vortex.ConfigurationField HierarchyQuietSelectedLowerShapeC1
open scoped Topology ENNReal
open HierarchyQuietSelectedLowerGraphMaximumC1

open HierarchyQuietSelectedPrefixLowerFieldC1

open HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1

open HierarchyQuietSelectedCommonProjectionsC1

open Set MeasureTheory Euler Vortex FullChartSmooth TransportMoment CorrectedEnergyStatic
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyMatchedLowerGradientBoundC1
open HierarchyMatchedLowerNeutralTailCouplingC1 ConfigurationField
open scoped ENNReal Topology

open HierarchyQuietSelectedCoarseComparisonC1

def CurrentGradientPaidSlopeData (Cs Cp Cc Ccentral CqShape CqPhase Clinear Cfine Csh Cph Caction Cpatch Cy M C q L T κ Λ τStar:ℝ)
    (n N:ℕ) (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  ∀j:Fin n,∀t∈Ioo (0:ℝ) T,(∀k:Fin n,t/Scales.tau q L k≤τStar)→
    ∀tinObs sObs:ℝ,time tinObs (Scales.tau q L n) sObs=t→
    (SelectedObservedCoarseSlopeHelper.ObservedSlopeData q L t tinObs sObs Ccentral CqShape CqPhase Clinear j n N Ω μ (Φ j.castSucc) ∧
    HierarchyQuietSelectedCoarseSlopeC1.ObservedPhysicalSlopeData q L t tinObs sObs Ccentral CqShape CqPhase Clinear j n N Ω μ (Φ j.castSucc) ∧
    (let path:=fun h z=>actualParameters q L (μ h) j (Φ j.castSucc h) (time tinObs (Scales.tau q L n) z)
      let paid:=SelectedFullyPaidCoarseSlopeHelper.paidBudget q L κ Λ t (1/8) M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear n N j μ Φ G
      ‖deriv (fun z=>path 1 z-path 0 z) sObs‖≤paid ∧ ∀ε>0,∀ᶠh:ℝ in 𝓝[>] 0,
        (‖path 1 (sObs+h)-path 0 (sObs+h)‖-‖path 1 sObs-path 0 sObs‖)/h<paid+ε)) ∧
    (let path:=fun h z=>actualParameters q L (μ h) j (Φ j.castSucc h) (time tinObs (Scales.tau q L n) z)
      let paid:=SelectedFullyPaidCoarseSlopeHelper.gradientBudget q L κ Λ t M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear Cfine n N j μ Φ G
      ‖deriv (fun z=>path 1 z-path 0 z) sObs‖≤paid ∧ ∀ε>0,∀ᶠh:ℝ in 𝓝[>] 0,
        (‖path 1 (sObs+h)-path 0 (sObs+h)‖-‖path 1 sObs-path 0 sObs‖)/h<paid+ε)

def FineConfigurationData (Cc q L T:ℝ) (n:ℕ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (Φ:Fin (n+1)→Fin 2→ℝ→ℝ):Prop:=
  ∀t∈Icc (0:ℝ) T,
    let d:=Scales.d q L n
    let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
    let b:=fun h k i=>center (μ h k i t)
    let c:=fun h=>HierarchyAlignedPositions.center b h n
    let y:=fun h i=>center (density d 1 (μ h n i t))
    let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
    let Y:=fun h=>HierarchyAlignedPositions.normalizedPosition q L b h n
    let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n
      (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
    (∀h i,Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h n i t) x • x) volume ∧
      y h i=d⁻¹ • b h n i) ∧
    (∀h,m h=d⁻¹ • c h) ∧
    (∀h,Y h=inverseConfiguration (p h)) ∧
    Q=(∑i:Fin 4,‖Y 0 i-Y 1 i‖) ∧
    Q=(∑i:Fin 4,‖inverseConfiguration (p 1) i-inverseConfiguration (p 0) i‖) ∧
    (∀i:Fin 4,‖Y 0 i-Y 1 i‖≤Cc*‖p 1-p 0‖) ∧
    Q≤4*Cc*‖p 1-p 0‖

def SelectedCoarsePaidSlopeCapability (Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ) (N:ℕ)
    (p:Parameters q L B N) (u:ℝ→VortexState) {hq₁:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)):Prop:=
  ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→∀T:ℝ,0<T→T≤1→
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    (∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→CenteredChart.axesCLM (fun i=>center (density (Scales.d q L k) 1 (μ 1 k i t)))∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→core k t≤Scales.d q L k*rn)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→∀i j:Fin 4,j≠i→
      (ap/2)*Scales.d q L k≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→core k t≤Scales.d q L k*(ap/64))→
    ∃Φ:Fin ((n:ℕ)+1)→Fin 2→ℝ→ℝ,
      (∀j:Fin ((n:ℕ)+1),GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j) Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ (Φ j)) ∧
      (∀j:Fin ((n:ℕ)+1),∀tin S:ℝ,∀Ψ:Fin 2→ℝ→ℝ,
        GivenCoefficientPairData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ Ψ→
        ∀h t,0≤t→t≤T→t≤tin+Scales.tau q L j*S→Φ j h t=Ψ h t) ∧
      (∀t∈Icc (0:ℝ) T,∀h (j:Fin ((n:ℕ)+1)),
        (∀i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
          Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ h j i t) x • x) volume ∧
          center (density (Scales.d q L j) 1 (μ h j i t))=(Scales.d q L j)⁻¹ • center (μ h j i t)) ∧
        (actualParameters q L (μ h) j (Φ j h) t).1∈smallSaddleBox ∧
        ‖(actualParameters q L (μ h) j (Φ j h) t).2.2‖≤1/16 ∧
        CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
          FullChartSmooth.inverseTuple (actualParameters q L (μ h) j (Φ j h) t)) ∧
      ∃G:Fin (n:ℕ)→Fin 4→Fin 2→ℝ→Space ℤ,
        GraphComparisonData (ap/2) q L T (1/4) Λ (1/2) (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar J Cp Cchart Cpatch Cproj Cy CphaseLower Ccompare (by norm_num)
          (fun _=>N) strength Ω μ n G ∧
        ActualCoordinateData q L T (1/4) Λ τStar Cy CphaseLower Ccompare μ n Φ G ∧
        coordinateMaximum q L (1/4) Λ μ n Φ G 0=0 ∧
        ActualLowerShapeData q L T (1/4) Λ τStar Cy Cshape μ n Φ G ∧
        GraphSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        GraphMaximumSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        AllPrefixLowerFieldData q L T (1/4) Λ τStar strength μ n G ∧
        CoordinateCommonReceiverData q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        ActualParameterJetsData q L T n N Ω μ Φ ∧
        ClosedParameterData q L T n μ Φ ∧
        CommonProjectionData Csh Cph q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        (∀j:Fin (n:ℕ),GlobalShapePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph (1/2) τStar Caction (fun _=>N) strength μ j (G j)) ∧
        CoarseShapePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar Cy Caction (fun _=>N) strength μ n Φ G ∧
        PaidFullGradientCoordinateData q L T (1/4) Λ τStar Cy Cfine (fun _=>N) μ n Φ G ∧
        CoarsePhasePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar Cy Cpatch (fun _=>N) strength μ n Φ G ∧
        CoarseObservedParameterData q L δ T τStar Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ n N Ω μ Φ ∧
        CurrentGradientPaidSlopeData Cs CnP Cc Ccentral CqShape CqPhase Clinear Cfine Csh Cph Caction Cpatch Cy
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph q L T (1/4) Λ τStar n N Ω μ Φ G ∧
        FineConfigurationData Cc q L T n μ Φ

private theorem strengthen_paid
    {Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ}
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    {Cquiet ε ηQuiet:ℝ}
    (hCs:0<Cs) (hCp:0<CnP) (hCc:1≤Cc)
    (hNthStatic:SelectedNthMeanBallGradientHelper.NthStaticBounds Cs CnP Cc)
    (hStatic:CoarseFullRhsNormCapability Ccentral CqShape CqPhase)
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hap:0<ap)
    (hCentral:1≤Ccentral) (hQShape:0<CqShape) (hQPhase:0<CqPhase) (hLinear:1≤Clinear)
    (hCy:1≤Cy) (hCgraph:1≤Cgraph) (hAction:1≤Caction) (hPatch:1≤Cpatch)
    (degrees:Finset ℕ)
    (hNumeric:QuietNumericalData q L B ε δ rn ηQuiet (2*Cquiet) degrees)
    (hQuiet:QuietData q L B δ rn Cquiet N eQ p)
    (hTagT:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (hOld:SelectedCoarseComparisonCapability Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT):
    SelectedCoarsePaidSlopeCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT:=by
  classical
  dsimp only [SelectedCoarsePaidSlopeCapability]
  intro ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.initialTag q L B p
    else TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let X:=fun (h:Fin 2)=>if h=0 then (eQ p).flow else (eT ψ).flow
  let Y:=fun (h:Fin 2)=>if h=0 then (eQ p).inverseFlow else (eT ψ).inverseFlow
  have hQP:=QuietHierarchyFiniteTagDataC1.properties hQuiet.2.1 hQuiet.2.2.2.2.2.2.2.2.1 p
  have hTP:=TriggeredHierarchyFiniteTagDataC1.properties p (u 0) hTagT ψ
  have hTransport (h:Fin 2):
      Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h) ∧
      (∀k:ℕ,∀i:Fin 4,Flow.ExactTransportOn 1 (μ h k i) (μ0 h k i) (X h)) ∧
      (∀k≤N,∀i:Fin 4,MemLp (μ0 h k i) 1 volume ∧ MemLp (μ0 h k i) ⊤ volume ∧
        (∀ᵐx∂(volume:Measure Plane),0≤μ0 h k i x) ∧ (∫x:Plane,μ0 h k i x)=1) ∧
      ∀k:ℕ,N<k→∀i:Fin 4,μ h k i=0:=by
    fin_cases h
    · exact ⟨hQP.1,hQP.2.2.2.2.2.1,fun k hk i=>⟨(hQP.2.2.2.2.2.2.1 k hk i).1,
        (hQP.2.2.2.2.2.2.1 k hk i).2.1,(hQP.2.2.2.2.2.2.1 k hk i).2.2.1,(hQP.2.2.2.2.2.2.1 k hk i).2.2.2.1⟩,
        fun k hk i=>(hQP.2.2.2.2.2.2.2 k hk i).2⟩
    · exact ⟨hTP.1,hTP.2.2.2.2.2.1,fun k hk i=>⟨(hTP.2.2.2.2.2.2.1 k hk i).1,
        (hTP.2.2.2.2.2.2.1 k hk i).2.1,(hTP.2.2.2.2.2.2.1 k hk i).2.2.1,(hTP.2.2.2.2.2.2.1 k hk i).2.2.2.1⟩,
        fun k hk i=>(hTP.2.2.2.2.2.2.2 k hk i).2⟩
  have hQData:=hQuiet.2.2.2.2.2.2.2.2.2.2
  have hTime (t:ℝ) (ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hEnd⟩
  have hCarrier (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (j:ℕ) (hj:j≤N) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
        (TransportedCanonicalReference.reference 1 (Ω h) t+(Scales.R L j:Plane))
        (δ*Scales.R L j)→μ h j i t x=0:=by
    fin_cases h
    · let k:Fin (N+1):=⟨j,Nat.lt_succ_of_le hj⟩
      have hReg:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L j)
        hQP.1 hQP.2.1 hQP.2.2.1 hQP.2.2.2.1
        (QuietHierarchyInitialCarrier.tag eQ p j) (QuietHierarchyInitialCarrier.initialTag q L B p j)
        (hQP.2.2.2.2.2.1 j)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).1)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).2.1)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).2.2.1)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).2.2.2.1)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).2.2.2.2.1)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).2.2.2.2.2) (Scales.R L j:Plane)
      exact ((hReg.2.2.2.2.2.1 t (hTime t ht) (δ*Scales.R L j)
        (mul_nonneg hδ.le (Scales.R_pos L j).le)).mp (hQData t (hTime t ht) k).2.2.1.le) i
    · have hReg:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L j)
        hTP.1 hTP.2.1 hTP.2.2.1 hTP.2.2.2.1
        (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ j)
        (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ j) (hTP.2.2.2.2.2.1 j)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).1)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).2.1)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).2.2.1)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).2.2.2.1)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).2.2.2.2.1)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).2.2.2.2.2) (Scales.R L j:Plane)
      exact ((hReg.2.2.2.2.2.1 t (hTime t ht) (δ*Scales.R L j)
        (mul_nonneg hδ.le (Scales.R_pos L j).le)).mp (hMacro t ht j hj)) i

  apply (hOld ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore).imp
  intro Φ hΦ
  refine ⟨hΦ.1,hΦ.2.1,hΦ.2.2.1,?_⟩
  apply hΦ.2.2.2.imp
  intro G hG
  have hRaw:=hG.1.1.1
  have hPoint:=hRaw.2.2.2.2.2.1
  have hRows:=hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hM:0≤7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+
      (1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)):=by positivity
  have hNew:CurrentGradientPaidSlopeData Cs CnP Cc Ccentral CqShape CqPhase Clinear Cfine Csh Cph Caction Cpatch Cy
      (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
      Cgraph q L T (1/4) Λ τStar n N Ω μ Φ G:=by
    intro j t ht hClock tinObs sObs hObs
    have hr:=hRows j t ht hClock tinObs sObs hObs
    have hParam (h:Fin 2):
        (actualParameters q L (μ h) j (Φ j.castSucc h) t).1∈smallSaddleBox ∧
        ‖(actualParameters q L (μ h) j (Φ j.castSucc h) t).2.2‖≤1/16 ∧
        CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
          FullChartSmooth.inverseTuple (actualParameters q L (μ h) j (Φ j.castSucc h) t):=by
      have hh:=hΦ.2.2.1 t ⟨ht.1.le,ht.2.le⟩ h j.castSucc
      exact ⟨hh.2.1,hh.2.2.1,hh.2.2.2⟩
    exact SelectedFullyPaidCoarseSlopeHelper.fully_gradient_paid_at hCs hCp hCc hNthStatic hStatic
      (zero_le_one.trans hCentral) (zero_le_one.trans hLinear) hQShape.le hQPhase.le
      (zero_le_one.trans hCy) hM (zero_le_one.trans hCgraph) (zero_le_one.trans hAction) (zero_le_one.trans hPatch)
      hq hNumeric.1 hNumeric.2.1 hδ hδmax j hn.le Ω
      (fun h=>(hTransport h).1) μ μ0
      (fun h k _ i=>(hTransport h).2.1 k i)
      (fun h k hk i=>((hTransport h).2.2.1 k hk i).1)
      (fun h k hk i=>((hTransport h).2.2.1 k hk i).2.1)
      (fun h k hk i=>((hTransport h).2.2.1 k hk i).2.2.1)
      (fun h k hk i=>((hTransport h).2.2.1 k hk i).2.2.2)
      ht (fun h=>hTime t ⟨ht.1.le,ht.2.le⟩) hObs
      (fun h=>TransportedCanonicalReference.reference 1 (Ω h) t)
      (fun h k hk i=>hCarrier h t ⟨ht.1.le,ht.2.le⟩ k hk i)
      (mean_ball_margin degrees hδ.le hNumeric j)
      Φ G hr.2.1 hr.2.2.1 hr.2.2.2 hParam hG.2.1
      hG.2.2.2.2.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hPoint j) hG.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hClock
  have hFine:FineConfigurationData Cc q L T n μ Φ:=by
    intro t ht
    exact SelectedNthMeanBallGradientHelper.fine_configuration_given_static hNthStatic q L n μ Φ t
      (fun h=>hΦ.2.2.1 t ht h (Fin.last n))
  exact ⟨hG.1,hG.2.1,hG.2.2.1,hG.2.2.2.1,hG.2.2.2.2.1,hG.2.2.2.2.2.1,hG.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hRows,hNew,hFine⟩

end EulerLean.Patch.HierarchyQuietSelectedCoarseSlopeC1
/-! PHYSICAL_FACTORY_START -/
namespace EulerLean.Patch.HierarchyQuietSelectedCoarseSlopeC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport CorrectedEnergyStatic
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open QuietHierarchyEulerParameterFamily HierarchyQuietSelectedGlobalPhaseC1
open HierarchyQuietSelectedGlobalPhaseResidualC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedNeutralUpperC1
open HierarchyQuietSelectedAngularPatchC1
open ReceiverShootingPhaseInterval (cw CW)
open scoped ENNReal Topology


open WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedCoefficientPathsC1
open HierarchyQuietSelectedCurrentConcentrationC1

open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open HierarchyMatchedLowerObserverIncrementC1 HierarchyMatchedLowerMeanIncrementC1
open HierarchyMatchedLowerMeanPointC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerMeanShapeCorrectionC1 HierarchyMatchedLowerMeanShapeSumC1
open HierarchyMatchedLowerMeanPointRemainderC1 HierarchyMatchedLowerReducedMeanDifferenceC1
open HierarchyMatchedLowerMeanPointGroupC1 HierarchyMatchedLowerMeanRemainderWeightsC1
open HierarchyMatchedLowerFullGradientCouplingC1 HierarchyMatchedLowerNeutralTailCouplingC1
open HierarchyMatchedLowerCenteredFieldC1 HierarchyMatchedLowerGraphCouplingC1 Vortex
open scoped ENNReal Topology

open HierarchyMatchedLowerCenteredPositionC1
open HierarchyMatchedLowerAlignedCenterC1

open HierarchyMatchedLowerPhaseProjectionC1 ConfigurationField

open HierarchyMatchedLowerPhaseProjectionC1 HierarchyMatchedLowerPhasePatchC1

open HierarchyMatchedLowerCoordinateComparisonC1 HierarchyMatchedLowerCoordinatePhaseC1


open HierarchyQuietSelectedLowerCoordinateC1

open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedLowerGraphSlopeC1
open HierarchySourceCurrentWeightedDefectC1
open MaterialStreamHessian FullChartSmooth HierarchyNormalizedRemoteSplit SourceQuadraticShapeDifference

open HierarchyQuietSelectedCurrentPatchC1

open HierarchyQuietSelectedStableRateC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedLowerGraphSlopeC1
open WeightedWienerSpace CircularMultiplier
open QuietHierarchyEulerParameterFamily CanonicalSpatialRescaling ClusterCorrectedTransport
open Vortex.ConfigurationField HierarchyQuietSelectedLowerShapeC1
open scoped Topology ENNReal
open HierarchyQuietSelectedLowerGraphMaximumC1

open HierarchyQuietSelectedPrefixLowerFieldC1

open HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1

open HierarchyQuietSelectedCommonProjectionsC1

open Set MeasureTheory Euler Vortex FullChartSmooth TransportMoment CorrectedEnergyStatic
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyMatchedLowerGradientBoundC1
open HierarchyMatchedLowerNeutralTailCouplingC1 ConfigurationField
open scoped ENNReal Topology

open HierarchyQuietSelectedCoarseComparisonC1

theorem exists_paid_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃Cs:ℝ,0<Cs ∧ ∃CnP:ℝ,0<CnP ∧ ∃Cc:ℝ,1≤Cc ∧
    SelectedNthMeanBallGradientHelper.NthStaticBounds Cs CnP Cc ∧
    ∃Cfine:ℝ,1≤Cfine ∧ ∃Ccentral:ℝ,1≤Ccentral ∧
    ∃CqShape:ℝ,0<CqShape ∧ ∃CqPhase:ℝ,0<CqPhase ∧
    CoarseInternalQuadraticCapability Ccentral CqShape CqPhase ∧
    CoarseFullRhsNormCapability Ccentral CqShape CqPhase ∧
    ∃Csh:ℝ,0<Csh ∧ ∃Cph:ℝ,0<Cph ∧ ∃Caction:ℝ,1≤Caction ∧
    ∃CbStable:ℝ,1≤CbStable ∧
    ∃CshapePatch:ℝ,0<CshapePatch ∧
    ∃Cshape:ℝ,0<Cshape ∧
    ∃Cy:ℝ,1≤Cy ∧ ∃CphaseLower:ℝ,0<CphaseLower ∧
    let Ccompare:=comparisonConstant Cy CphaseLower
    0<Ccompare ∧ ∃Cproj:ℝ,0<Cproj ∧ ∃Cp:ℝ,0<Cp ∧ ∃Cchart:ℝ,1≤Cchart ∧ ∃Cpatch:ℝ,1≤Cpatch ∧
    let R:=(1/2)/4
    let Ctotal:=(512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2
    let Ban:=16/(ap/2)
    let _M:=7*Ctotal*Ban
    ∃ηGraph∈Ioo (0:ℝ) (R/16),∃τStar>0,∃Λ>0,∃Cgraph≥1,∃J≥0,
      Λ*τStar≤(1/4)/4 ∧
    ∃Cupper>0,∃Cupperproj>0,
    ∃Cscaled>0,∃Cquad>0,∃Clinear≥1,∃Cres>0,∃Cphase>0,∃sEnt>0,
    let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    ∃ηQuiet>0,ηQuiet<1 ∧ ∃Cquiet≥1,
    HierarchyQuietConcentrationC1.TechnicalData rn Cpaper ηQuiet Cquiet ∧
    let Cvar:=2*Cquiet
    let CpatchQ:=patchConstant Cvar Cres
    0<CpatchQ ∧
    let Cevt:=eventConstant Cvar
    let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∃K:ℝ,16≤K ∧ ∃a<0,∃u:ℝ→VortexState,∃C₀>0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
      ∃Cstar≥1,∃Ltop:ℝ,Lbase≤Ltop ∧ 0≤Ltop ∧
      TopUniformData q Bquiet rn ap Rpair Cpair Cstar K Ltop ηPair δPair δ u hq ∧
      ∃Cr:ℝ,0<Cr ∧ ∃Ccoef:ℝ,1≤Ccoef ∧
      ∀Lrequest:ℝ,∃L:ℝ,max Ltop Lrequest≤L ∧ QuietNumericalData q L Bquiet ε δ rn ηQuiet Cvar degrees ∧
      HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L
        (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda) c δ rn Cquiet ∧
      (∀n:ℕ,Bquiet*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,(Ccoef*Bquiet)*Scales.ReferenceBox.width q L n<1/16) ∧
      CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn Cquiet Cr ∧
      AuxiliaryData q L sEnt u ∧
      (∀j:ℕ,Scales.eta q L j<ηGraph) ∧
      ∀N:ℕ,∃eQ:∀p:Parameters q L Bquiet N,LagrangianEulerEvolution q
        (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) (QuietHierarchyEulerParameterFamily.initial q L Bquiet p),
      ∃pquiet:Parameters q L Bquiet N,QuietData q L Bquiet δ rn Cquiet N (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ pquiet ∧
      ∃eT:∀ψ:ℝ,LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
        (TriggeredHierarchyInitialData.initial q L Bquiet pquiet (u 0) ψ),
      TriggeredHierarchyTopInitializationUniformC1.TopInitializationData
        q L Bquiet rn ap Rpair Cpair Cstar K N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      LowerMatchingData q L Bquiet N pquiet u (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      InitialMeanData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      HierarchyQuietSelectedAdjacentLineC1.AdjacentLineCapability q L Bquiet δ c N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialAlignmentData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialComparisonData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPhaseCapability q L Bquiet δ Cphase N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedResidualCapability q L Bquiet δ Cphase Cres N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedRelativePhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT  ∧
      QuietOffsetGrowthData q L Cevt N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedScaledPhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      UpperData q L δ Cupper Cupperproj N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      QuietPatchBudgetData q L δ rn Cvar N (eQ pquiet).vorticity (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedQuietPatchCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoefficientPathsCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentConcentrationCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerCoordinateCapability q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerShapeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerGraphSlopeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentPatchCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt CshapePatch
        Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      QuietStableData q L Cvar CbStable N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedLowerGraphMaximumCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPrefixLowerFieldCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonLowerJetsCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonProjectionsCapability Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoarseComparisonCapability Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoarsePaidSlopeCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT :=by
  obtain ⟨Cs,hCs,CnP,hCnP,Cc,hCc,hNthStatic⟩:=exists_projection_static
  refine ⟨Cs,hCs,CnP,hCnP,Cc,hCc,hNthStatic,?_⟩
  apply (HierarchyQuietSelectedCoarseComparisonC1.exists_constants
    hq hCfr hStar0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase).imp
  intro Cfine hCfineData
  refine ⟨hCfineData.1,?_⟩
  apply hCfineData.2.imp
  intro Ccentral hCentralData
  refine ⟨hCentralData.1,?_⟩
  apply hCentralData.2.imp
  intro CqShape hQShapeData
  refine ⟨hQShapeData.1,?_⟩
  apply hQShapeData.2.imp
  intro CqPhase hQPhaseData
  have hRhsStatic:=hQPhaseData.2.2.1
  refine ⟨hQPhaseData.1,hQPhaseData.2.1,hRhsStatic,?_⟩
  apply hQPhaseData.2.2.2.imp
  intro Csh hSh
  refine ⟨hSh.1,?_⟩
  apply hSh.2.imp
  intro Cph hPh
  refine ⟨hPh.1,?_⟩
  apply hPh.2.imp
  intro Caction hAction
  refine ⟨hAction.1,?_⟩
  apply hAction.2.imp
  intro CbStable h0
  refine ⟨h0.1,?_⟩
  apply h0.2.imp
  intro CshapePatch h1
  refine ⟨h1.1,?_⟩
  apply h1.2.imp
  intro Cshape h2
  refine ⟨h2.1,?_⟩
  apply h2.2.imp
  intro Cy h3
  refine ⟨h3.1,?_⟩
  apply h3.2.imp
  intro CphaseLower h4
  refine ⟨h4.1,h4.2.1,?_⟩
  apply h4.2.2.imp
  intro Cproj h5
  refine ⟨h5.1,?_⟩
  apply h5.2.imp
  intro Cp h6
  refine ⟨h6.1,?_⟩
  apply h6.2.imp
  intro Cchart h7
  refine ⟨h7.1,?_⟩
  apply h7.2.imp
  intro Cpatch h8
  refine ⟨h8.1,?_⟩
  apply h8.2.imp
  intro ηGraph h9
  refine ⟨h9.1,?_⟩
  apply h9.2.imp
  intro τStar h10
  refine ⟨h10.1,?_⟩
  apply h10.2.imp
  intro Λ h11
  refine ⟨h11.1,?_⟩
  apply h11.2.imp
  intro Cgraph h12
  refine ⟨h12.1,?_⟩
  apply h12.2.imp
  intro J h13
  refine ⟨h13.1,h13.2.1,?_⟩
  apply h13.2.2.imp
  intro Cupper h14
  refine ⟨h14.1,?_⟩
  apply h14.2.imp
  intro Cupperproj h15
  refine ⟨h15.1,?_⟩
  apply h15.2.imp
  intro Cscaled h16
  refine ⟨h16.1,?_⟩
  apply h16.2.imp
  intro Cquad h17
  refine ⟨h17.1,?_⟩
  apply h17.2.imp
  intro Clinear h18
  refine ⟨h18.1,?_⟩
  apply h18.2.imp
  intro Cres h19
  refine ⟨h19.1,?_⟩
  apply h19.2.imp
  intro Cphase h20
  refine ⟨h20.1,?_⟩
  apply h20.2.imp
  intro sEnt h21
  refine ⟨h21.1,?_⟩
  apply h21.2.imp
  intro ηQuiet h22
  refine ⟨h22.1,h22.2.1,?_⟩
  apply h22.2.2.imp
  intro Cquiet h23
  refine ⟨h23.1,h23.2.1,h23.2.2.1,?_⟩
  apply h23.2.2.2.imp
  intro Rpair h24
  refine ⟨h24.1,h24.2.1,h24.2.2.1,?_⟩
  apply h24.2.2.2.imp
  intro δPair h25
  refine ⟨h25.1,h25.2.1,?_⟩
  apply h25.2.2.imp
  intro ηPair h26
  refine ⟨h26.1,h26.2.1,h26.2.2.1,?_⟩
  apply h26.2.2.2.imp
  intro Cpair h27
  refine ⟨h27.1,?_⟩
  apply h27.2.imp
  intro K h28
  refine ⟨h28.1,?_⟩
  apply h28.2.imp
  intro a h29
  refine ⟨h29.1,?_⟩
  apply h29.2.imp
  intro u h30
  apply h30.imp
  intro C₀ h31
  refine ⟨h31.1,h31.2.1,?_⟩
  apply h31.2.2.imp
  intro Cstar h32
  refine ⟨h32.1,?_⟩
  apply h32.2.imp
  intro Ltop h33
  refine ⟨h33.1,h33.2.1,h33.2.2.1,?_⟩
  apply h33.2.2.2.imp
  intro Cr h34
  refine ⟨h34.1,?_⟩
  apply h34.2.imp
  intro Ccoef h35
  refine ⟨h35.1,?_⟩
  intro Lrequest
  apply (h35.2 Lrequest).imp
  intro L hLData
  have hNumeric:=hLData.2.1
  have hFamilies:=hLData.2.2.2.2.2.2.2.2.2
  refine ⟨hLData.1,hNumeric,hLData.2.2.1,hLData.2.2.2.1,hLData.2.2.2.2.1,
    hLData.2.2.2.2.2.1,hLData.2.2.2.2.2.2.1,hLData.2.2.2.2.2.2.2.1,
    hLData.2.2.2.2.2.2.2.2.1,?_⟩
  intro N
  apply (hFamilies N).imp
  intro eQ hQ
  apply hQ.imp
  intro pquiet hQData
  have hQuiet:=hQData.1
  refine ⟨hQuiet,?_⟩
  apply hQData.2.imp
  intro eT hFam
  have hCoarse:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNew:=strengthen_paid hCs hCnP hCc hNthStatic hRhsStatic hq hδ hδmax hap
    hCentralData.1 hQShapeData.1 hQPhaseData.1 h18.1 h3.1 h12.1 hAction.1 h8.1
    degrees hNumeric hQuiet hFam.1.2.1 hCoarse
  exact ⟨hFam.1,hFam.2.1,hFam.2.2.1,hFam.2.2.2.1,hFam.2.2.2.2.1,hFam.2.2.2.2.2.1,hFam.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hCoarse,hNew⟩

end EulerLean.Patch.HierarchyQuietSelectedCoarseSlopeC1

namespace EulerLean.Patch.HierarchyQuietSelectedCoarseSlopeC1
open Set MeasureTheory Euler Vortex FullChartSmooth CorrectedEnergyStatic CanonicalSpatialRescaling
open HierarchyQuietSelectedLowerCoordinateC1

/-- The normalized centered configurations on any already chosen pair of
material charts. The inverse-chart Lipschitz constant is fixed before
the hierarchy, both histories, and all their real phase lifts. -/
theorem fine_configuration_of_charts : ∃ Cc ≥ (1:ℝ),
    ∀ (q L T : ℝ) (n : ℕ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
      (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ),
    (∀ t ∈ Icc (0:ℝ) T, ∀ h : Fin 2,
      let d := Scales.d q L n
      let p := actualParameters q L (μ h) n (Φ (Fin.last n) h) t
      (∀ i, Integrable (fun x : Plane => μ h n i t x • x) volume ∧
        Integrable (fun x : Plane => density d 1 (μ h n i t) x • x) volume ∧
        center (density d 1 (μ h n i t))=d⁻¹ • center (μ h n i t)) ∧
      p.1 ∈ smallSaddleBox ∧ ‖p.2.2‖ ≤ 1/16 ∧
      CenteredChart.axesCLM (fun i => center (density d 1 (μ h n i t)))=inverseTuple p) →
    FineConfigurationData Cc q L T n μ Φ := by
  obtain ⟨_,_,_,_,Cc,hCc,hStatic⟩ := exists_projection_static
  refine ⟨Cc,hCc,?_⟩
  intro q L T n μ Φ hRows t ht
  exact SelectedNthMeanBallGradientHelper.fine_configuration_given_static hStatic q L n μ Φ t (hRows t ht)

end EulerLean.Patch.HierarchyQuietSelectedCoarseSlopeC1
