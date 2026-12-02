import EulerLean.Patch.HierarchyQuietSelectedCurrentPatchC1
import EulerLean.Patch.HierarchySourceStableBoundC1
import EulerLean.Vortex.SourceStableRateDifference

/-! Actual stable-rate positivity on the SAME selected quiet family.
The static stable constant is fixed first; one all-later width threshold
precedes the retained cofinal chooser last. No stopped guard is assumed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedStableRateC1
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

/-- OUTPUT only: actual quiet stable size and the literal stable-rate lower bound. -/
def QuietStableData (q L Cvar Cb:ℝ) (N:ℕ)
    (μ:ℕ → Fin 4 → ℝ → Plane → ℝ):Prop:=
  ∀n:ℕ,n≤N → ∀t∈Icc (0:ℝ) 1,
    let γ:=HierarchySourceCurrentWeightedDefectC1.axes q L n μ t
    let pQ:SourceSaddleRateDifference.Shape:=
      (Intrinsic.A γ.1.1 γ.1.2,ActualSaddle.U γ.1.1 γ.1.2,ActualSaddle.V γ.1.1 γ.1.2)
    |pQ.2.2|≤HierarchySourceStableBoundC1.stableConstant Cvar*Scales.ReferenceBox.width q L n ∧
    Cb*|pQ.2.2|≤1/16 ∧
    ∀pTrig∈smallSaddleBox,lambda/2≤SourceStableRateDifference.stableRate pTrig pQ

private theorem quiet_stable : ∃Cb:ℝ,1≤Cb ∧
    ∀{q L δ r C ε η:ℝ}{N:ℕ}{hq0:1<q},3≤q → 0<δ → δ≤1/64 → 0<r → r≤1/16 → 1≤C →
    ∀degrees:Finset ℕ,
    let Cvar:=2*C
    let B:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    QuietNumericalData q L B ε δ r η Cvar degrees →
    ∀{e:∀p:Parameters q L B N,LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
      {pquiet:Parameters q L B N},QuietData q L B δ r C N e pquiet →
    ∀n:ℕ,n≤N → ∀t∈Icc (0:ℝ) 1,
      let μ:=QuietHierarchyInitialCarrier.tag e pquiet
      let γ:=HierarchySourceCurrentWeightedDefectC1.axes q L n μ t
      let pQ:SourceSaddleRateDifference.Shape:=
        (Intrinsic.A γ.1.1 γ.1.2,ActualSaddle.U γ.1.1 γ.1.2,ActualSaddle.V γ.1.1 γ.1.2)
      |pQ.2.2|≤HierarchySourceStableBoundC1.stableConstant Cvar*Scales.ReferenceBox.width q L n ∧
      ((Cb*B)*Scales.ReferenceBox.width q L n≤1/16 →
        ∀pTrig∈smallSaddleBox,lambda/2≤SourceStableRateDifference.stableRate pTrig pQ):=by
  obtain ⟨Cb,hCb,hCoefficient⟩:=SourceStableRateDifference.exists_bound
  refine ⟨Cb,hCb,?_⟩
  intro q L δ r C ε η N hq0 hq hδ hδmax hr hrmax hC degrees
  dsimp only
  intro hNumeric e pquiet hQuiet
  classical
  let Cvar:=2*C
  let B:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
  let CV:=HierarchySourceStableBoundC1.stableConstant Cvar
  have hL:=hNumeric.1
  have hScale:=hNumeric.2.1
  have hTag:=hQuiet.2.1
  have hPrefix:=hQuiet.2.2.2.2.2.2.2.2.1
  have hData:=hQuiet.2.2.2.2.2.2.2.2.2.2
  let μ:=QuietHierarchyInitialCarrier.tag e pquiet
  let μ0:=QuietHierarchyInitialCarrier.initialTag q L B pquiet
  let F:=IntervalContinuousFlow.forward 1 (fun s=>canonicalVelocity ((e pquiet).vorticity s))
  let Z:=TransportedCanonicalReference.reference 1 (e pquiet).vorticity
  obtain ⟨hflow,hΩtr,hΩ1,hΩTop,hInit,htr,hTags,_⟩:=
    QuietHierarchyFiniteTagDataC1.properties hTag hPrefix pquiet
  have hInitAE:(QuietHierarchyEulerParameterFamily.initial q L B pquiet)=ᵐ[volume]
      HierarchyVelocitySplitting.density q L N strength μ0:=
    Eventually.of_forall fun x=>congrFun hInit x
  have hRegular (k:Fin (N+1)):=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L k)
    hflow hΩtr hΩ1 hΩTop (μ k) (μ0 k) (htr k)
    (fun i=>(hTags k (Nat.le_of_lt_succ k.isLt) i).1)
    (fun i=>(hTags k (Nat.le_of_lt_succ k.isLt) i).2.1)
    (fun i=>(hTags k (Nat.le_of_lt_succ k.isLt) i).2.2.1)
    (fun i=>(hTags k (Nat.le_of_lt_succ k.isLt) i).2.2.2.1)
    (fun i=>(hTags k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.1)
    (fun i=>(hTags k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.2) (Scales.R L k:Plane)
  have hMacro:∀t∈Icc (0:ℝ) 1,∀j≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j) → μ j i t x=0:=by
    intro t ht j hj i
    let k:Fin (N+1):=⟨j,Nat.lt_succ_of_le hj⟩
    exact (((hRegular k).2.2.2.2.2.1 t ht (δ*Scales.R L j)
      (mul_nonneg hδ.le (Scales.R_pos L j).le)).mp (hData t ht k).2.2.1.le) i
  have hNow1 (j:ℕ) (hj:j≤N) (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (i:Fin 4):MemLp (μ j i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j i) (hTags j hj i).1 t ht).1
  have hNowTop (j:ℕ) (hj:j≤N) (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (i:Fin 4):MemLp (μ j i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j i) (hTags j hj i).2.1 t ht).1
  have hProb (j:ℕ) (hj:j≤N) (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (i:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr j i t ht) (memLp_one_iff_integrable.mp (hTags j hj i).1) (hTags j hj i).2.2.1
  have hMom (j:ℕ) (hj:j≤N) (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (i:Fin 4):
      Integrable (fun x:Plane=>μ j i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ j i t) x • x) volume ∧
      center (density (Scales.d q L j) 1 (μ j i t))=(Scales.d q L j)⁻¹ • center (μ j i t):=
    (hRegular ⟨j,Nat.lt_succ_of_le hj⟩).2.2.2.2.2.2.2.2.1 t ht i
  have hCenters (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (j:ℕ) (hj:j≤N) (i:Fin 4):
      centers (μ j) i t∈Metric.closedBall (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j):=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall
      (hNow1 j hj t ht i) (hNowTop j hj t ht i) (hProb j hj t ht i).2.1
      ((hProb j hj t ht i).2.2.trans (hTags j hj i).2.2.2.1)
      (mul_nonneg hδ.le (Scales.R_pos L j).le) (hMacro t ht j hj i)).2.2
  have hBox (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (j:ℕ) (hj:j≤N):
      HierarchySourceCurrentWeightedDefectC1.axes q L j μ t∈SourceQuietChartClosure.sourceBox:=
    interior_subset (hData t ht ⟨j,Nat.lt_succ_of_le hj⟩).1
  have hCvar:0≤Cvar:=by dsimp only [Cvar];linarith only [hC]
  have hCV:0≤CV:=by
    have hs:0<HierarchySourceStableBoundC1.shapeConstant:=
      (Classical.choose_spec HierarchySourceShapeDynamicsC1.exists_bound).1
    have ho:0≤HierarchySourceMidpointScaleC1.offsetConstant Cvar:=
      (sq_nonneg _).trans (le_max_right _ _)
    dsimp only [CV,HierarchySourceStableBoundC1.stableConstant]
    positivity
  have hCVB:CV≤B:=by change CV≤CV+1;linarith only
  have hRef:=TransportedCanonicalReference.bounds (q:=(3:ℝ))
    (M:=(eLpNorm (QuietHierarchyEulerParameterFamily.initial q L B pquiet) 1 volume).toReal+
      (eLpNorm (QuietHierarchyEulerParameterFamily.initial q L B pquiet) (ENNReal.ofReal 3) volume).toReal)
    zero_lt_one (by norm_num) hflow hΩtr hΩ1 hΩTop le_rfl
  have hStable (n:ℕ) (hn:n≤N):∀t∈Icc (0:ℝ) 1,
      |HierarchySourceCurrentWeightedDefectC1.stable q L n μ t|≤CV*Scales.ReferenceBox.width q L n:=by
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let S:ℝ:=1/τ
    let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
    have hd:0<d:=Scales.d_pos q L n
    have hτ:0<τ:=Scales.tau_pos q L n
    have hTime (v:ℝ) (hv:v∈Icc (0:ℝ) S):time 0 τ v∈Icc (0:ℝ) 1:=by
      constructor
      · simpa only [time,zero_add] using mul_nonneg hτ.le hv.1
      · simpa only [time,zero_add,mul_comm] using (le_div_iff₀ hτ).mp hv.2
    obtain ⟨θ,hθ⟩:=SourceQuietChartPaths.exists_phase
      (HierarchySourceCurrentWeightedDefectC1.axes q L n μ) (Icc (0:ℝ) 1) (fun t ht=>hBox t ht n hn)
    let AF:=fun v=>HierarchySourceCurrentWeightedDefectC1.action q L n μ (time 0 τ v)
    let UF:=fun v=>HierarchySourceCurrentWeightedDefectC1.unstable q L n μ (time 0 τ v)
    let VF:=fun v=>HierarchySourceCurrentWeightedDefectC1.stable q L n μ (time 0 τ v)
    let ΞF:=fun v=>HierarchySourceCurrentWeightedDefectC1.offset q L n μ (time 0 τ v)
    let ΘF:=fun v=>θ (time 0 τ v)
    have hCoord (v:ℝ) (hv:v∈Icc (0:ℝ) S):|AF v-1|≤1/16 ∧ |UF v|≤1/16 ∧ |VF v|≤1/16 ∧
        ‖ΞF v‖≤1/16 ∧ HierarchySourceCurrentWeightedDefectC1.axes q L n μ (time 0 τ v)=
          FullChartSmooth.inverseTuple ((AF v,UF v,VF v),(ΘF v,ΞF v)):=hθ _ (hTime v hv)
    have hChartN (v:ℝ) (hv:v∈Icc (0:ℝ) S):CenteredChart.axesCLM (fun i=>centers ν i v)=
        FullChartSmooth.inverseTuple ((AF v,UF v,VF v),(ΘF v,ΞF v)):=
      (hCoord v hv).2.2.2.2
    have hRadius (t:ℝ) (ht:t∈Icc (0:ℝ) 1):∀i,
        ‖centers (μ n) i t-Vortex.centroid (centers (μ n) 0 t) (centers (μ n) 1 t)
          (centers (μ n) 2 t) (centers (μ n) 3 t)‖≤2*d:=by
      let v:=t/τ
      have hv:v∈Icc (0:ℝ) S:=⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
      have htv:time 0 τ v=t:=by rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
      have hChartCurrent:CenteredChart.axesCLM (fun i=>center (density d 1 (μ n i t)))=
          FullChartSmooth.inverseTuple ((AF v,UF v,VF v),(ΘF v,ΞF v)):=by
        simpa only [HierarchySourceCurrentWeightedDefectC1.axes,htv] using (hCoord v hv).2.2.2.2
      exact (SourceChartPhysicalRadiusC1.bound_at hd (μ n · t) (hNowTop n hn t ht)
        (fun _=>Z t+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n) (hMacro t ht n hn)
        (hCoord v hv).1 (hCoord v hv).2.1 (hCoord v hv).2.2.1 (hCoord v hv).2.2.2.1 hChartCurrent).2
    have hSupp (v:ℝ) (hv:v∈Icc (0:ℝ) S) (i:Fin 4):∀ᵐx∂(volume:Measure Plane),
        x∉Metric.ball (centers ν i v) r → ν i v x=0:=by
      let t:=time 0 τ v
      have ht:t∈Icc (0:ℝ) 1:=hTime v hv
      let k:Fin (N+1):=⟨n,Nat.lt_succ_of_le hn⟩
      have hPhysical:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (μ n i t)) (d*(r/2)) → μ n i t x=0:=
        (((hRegular k).2.2.2.2.1 t ht (d*(r/2)) (by positivity)).mp (hData t ht k).2.1.le) i
      have hScaleCarrier:=SourceCenteredCarrierScalingC1.properties (r:=r/2) hd (hNowTop n hn t ht i)
        (hMacro t ht n hn i)
      have hSmall:=hScaleCarrier.2.2.2.mp hPhysical
      filter_upwards [hSmall] with x hx
      intro hout
      apply hx
      intro hin
      apply hout
      apply Metric.mem_ball.mpr
      exact (Metric.mem_closedBall.mp hin).trans_lt (by linarith only [hr])
    have hDisk (i:Fin 4):μ0 n i=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
        ((Scales.R L n:Plane)+d • CenteredGeometry.configuration 1 (pquiet.val ⟨n,Nat.lt_succ_of_le hn⟩) 0 0 0 i):=by
      apply Eventually.of_forall
      intro x
      change QuietHierarchyInitialCarrier.initialTag q L B pquiet n i x=_
      simp only [QuietHierarchyInitialCarrier.initialTag,dif_pos hn,QuietHierarchyEulerParameterFamily.centers]
      rfl
    have hUinit:|pquiet.val ⟨n,Nat.lt_succ_of_le hn⟩|≤1/16:=
      (pquiet.property _).trans (hNumeric.2.2.2.2.2.2.2.2.2.1 n).le
    have hVariance:∀t∈Icc (0:ℝ) 1,(∑i,variance (μ n i t))≤4*Cvar*(Scales.a q L n)^2:=by
      intro t ht
      have hh:=(hData t ht ⟨n,Nat.lt_succ_of_le hn⟩).2.2.2.le
      rw [show 4*Cvar=8*C by change 4*(2*C)=8*C;ring]
      exact hh
    have hBound:=HierarchySourceStableBoundC1.bound zero_lt_one le_rfl hq hL hScale hδ hδmax hCvar hr hrmax
      hn (hNumeric.2.2.2.2.1 n) hflow hΩtr hΩ1 hΩTop μ μ0 (fun k _ i=>htr k i) hInitAE
      (fun k hk i=>(hTags k hk i).1) (fun k hk i=>(hTags k hk i).2.1)
      (fun k hk i=>(hTags k hk i).2.2.1) (fun k hk i=>(hTags k hk i).2.2.2.1)
      (fun k hk i=>(hTags k hk i).2.2.2.2.1) (fun k hk i=>(hTags k hk i).2.2.2.2.2)
      Z hRef.1.continuous.continuousOn hMacro (fun t ht=>hCenters t ht n hn) hRadius hVariance
      (Scales.R L n:Plane) (pquiet.val ⟨n,Nat.lt_succ_of_le hn⟩) 0 hUinit hDisk hSupp
      AF UF VF ΘF ΞF (fun v hv=>(hCoord v hv).1) (fun v hv=>(hCoord v hv).2.1)
      (fun v hv=>(hCoord v hv).2.2.1) (fun v hv=>(hCoord v hv).2.2.2.1) hChartN
    intro t ht
    have hh:=hBound.2.2.2.2.2.2.2.2.1 t ht
    simpa only [VF,τ,CV,Scales.ReferenceBox.width,time,zero_add,
      mul_div_cancel₀ _ (Scales.tau_pos q L n).ne'] using hh
  intro n hn t ht
  have hCoordinates:=SourceQuietChartPaths.coordinates (hBox t ht n hn)
  have hV:|ActualSaddle.V (HierarchySourceCurrentWeightedDefectC1.axes q L n μ t).1.1
      (HierarchySourceCurrentWeightedDefectC1.axes q L n μ t).1.2|≤CV*Scales.ReferenceBox.width q L n:=by
    simpa only [HierarchySourceCurrentWeightedDefectC1.stable,hCoordinates.2.1] using hStable n hn t ht
  refine ⟨hV,?_⟩
  intro hSmall pTrig hpTrig
  have hWidth:0≤Scales.ReferenceBox.width q L n:=add_nonneg
    (mul_nonneg (Scales.tau_pos q L n).le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) (sq_nonneg _)
  have hCb0:0≤Cb:=le_trans zero_le_one hCb
  have hMid:Cb*(CV*Scales.ReferenceBox.width q L n)≤(Cb*B)*Scales.ReferenceBox.width q L n:=by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hCVB hWidth) hCb0
  have hGuard:Cb*|ActualSaddle.V (HierarchySourceCurrentWeightedDefectC1.axes q L n μ t).1.1
      (HierarchySourceCurrentWeightedDefectC1.axes q L n μ t).1.2|≤1/16:=
    (mul_le_mul_of_nonneg_left hV hCb0).trans (hMid.trans hSmall)
  have hpQ:(Intrinsic.A (HierarchySourceCurrentWeightedDefectC1.axes q L n μ t).1.1
      (HierarchySourceCurrentWeightedDefectC1.axes q L n μ t).1.2,
      ActualSaddle.U (HierarchySourceCurrentWeightedDefectC1.axes q L n μ t).1.1
        (HierarchySourceCurrentWeightedDefectC1.axes q L n μ t).1.2,
      ActualSaddle.V (HierarchySourceCurrentWeightedDefectC1.axes q L n μ t).1.1
        (HierarchySourceCurrentWeightedDefectC1.axes q L n μ t).1.2)∈smallSaddleBox:=by
    have hh:=hCoordinates
    rw [hh.1,hh.2.1] at hh
    refine ⟨?_,?_,?_⟩ <;> constructor <;>
      linarith [(abs_le.mp hh.2.2.1).1,(abs_le.mp hh.2.2.1).2,
        (abs_le.mp hh.2.2.2.1).1,(abs_le.mp hh.2.2.2.1).2,
        (abs_le.mp hh.2.2.2.2.1).1,(abs_le.mp hh.2.2.2.2.1).2]
  exact (hCoefficient pTrig hpTrig _ hpQ).2.2 hGuard


/-- The entire current-patch selected producer, with the actual quiet stable guard. -/
theorem exists_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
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
      QuietStableData q L Cvar CbStable N (QuietHierarchyInitialCarrier.tag eQ pquiet) :=by
  obtain ⟨CbStable,hCbStable,hQuietStable⟩:=quiet_stable
  refine ⟨CbStable,hCbStable,?_⟩
  obtain ⟨CshapePatch,hCshapePatch,Cshape,hCshape,Cy,hCy,CphaseLower,hCphaseLower,hCompare,
    Cproj,hCproj,Cp,hCp,Cchart,hCchart,Cpatch,hCpatch,
    ηGraph,hηGraph,τStar,hτStar,Λ,hΛ,Cgraph,hCgraph,J,hJ,hTime,
    Cupper,hCupper,Cupperproj,hCupperproj,Cscaled,hCscaled,Cquad,hCquad,Clinear,hClinear,
    Cres,hCres,Cphase,hCphase,sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,hPatchPos,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,hChooser⟩:=HierarchyQuietSelectedCurrentPatchC1.exists_constants
      hq hCfr hStar0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  let Cvar:=2*Cquiet
  let CV:=HierarchySourceStableBoundC1.stableConstant Cvar
  let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
  have hCvar:0≤Cvar:=by dsimp only [Cvar];linarith only [hCquiet]
  have hCV:0≤CV:=by
    have hs:0<HierarchySourceStableBoundC1.shapeConstant:=
      (Classical.choose_spec HierarchySourceShapeDynamicsC1.exists_bound).1
    have ho:0≤HierarchySourceMidpointScaleC1.offsetConstant Cvar:=
      (sq_nonneg _).trans (le_max_right _ _)
    dsimp only [CV,HierarchySourceStableBoundC1.stableConstant]
    positivity
  have hB:0≤Bquiet:=by change 0≤CV+1;linarith only [hCV]
  have hCVB:CV≤Bquiet:=by change CV≤CV+1;linarith only
  have hCb0:0≤CbStable:=le_trans zero_le_one hCbStable
  obtain ⟨LV,hLV⟩:=eventually_atTop.mp
    (Scales.ReferenceBox.eventually_all_small (B:=CbStable*Bquiet) hq (mul_nonneg hCb0 hB)
      (show (0:ℝ)<1/16 by norm_num))
  refine ⟨CshapePatch,hCshapePatch,Cshape,hCshape,Cy,hCy,CphaseLower,hCphaseLower,hCompare,
    Cproj,hCproj,Cp,hCp,Cchart,hCchart,Cpatch,hCpatch,
    ηGraph,hηGraph,τStar,hτStar,Λ,hΛ,Cgraph,hCgraph,J,hJ,hTime,
    Cupper,hCupper,Cupperproj,hCupperproj,Cscaled,hCscaled,Cquad,hCquad,Clinear,hClinear,
    Cres,hCres,Cphase,hCphase,sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,hPatchPos,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,?_⟩
  intro Lrequest
  obtain ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,hη,hFamilies⟩:=
    hChooser (max Lrequest LV)
  have hLLV:LV≤L:=(le_max_right Lrequest LV).trans ((le_max_right Ltop _).trans hL)
  have hRequest:max Ltop Lrequest≤L:=max_le ((le_max_left Ltop _).trans hL)
    ((le_max_left Lrequest LV).trans ((le_max_right Ltop _).trans hL))
  have hSmall:∀n:ℕ,(CbStable*Bquiet)*Scales.ReferenceBox.width q L n<1/16:=(hLV L hLLV).2
  refine ⟨L,hRequest,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,hη,?_⟩
  intro N
  obtain ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,
    hResidual,hRelative,hGrowth,hScaled,hNeutral,hUpper,hBudget,hPatch,hPaths,hCurrent,hCoordinate,
    hLowerShape,hGraphSlope,hCurrentPatch⟩:=hFamilies N
  have hrn16:rn≤1/16:=hrnmax.trans
    ((div_le_div_of_nonneg_right hapmax (by norm_num : (0:ℝ)≤64)).trans (by norm_num))
  have hActual:=hQuietStable hq hδ hδmax hrn hrn16 hCquiet degrees hNumeric hQuiet
  have hNew:QuietStableData q L Cvar CbStable N (QuietHierarchyInitialCarrier.tag eQ pquiet):=by
    dsimp only [QuietStableData]
    intro n hn t ht
    have hh:=hActual n hn t ht
    refine ⟨hh.1,?_,hh.2 (hSmall n).le⟩
    have hw:0≤Scales.ReferenceBox.width q L n:=add_nonneg
      (mul_nonneg (Scales.tau_pos q L n).le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) (sq_nonneg _)
    have hPay:CbStable*(CV*Scales.ReferenceBox.width q L n)≤
        (CbStable*Bquiet)*Scales.ReferenceBox.width q L n:=by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hCVB hw) hCb0
    exact (mul_le_mul_of_nonneg_left hh.1 hCb0).trans (hPay.trans (hSmall n).le)
  exact ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,
    hResidual,hRelative,hGrowth,hScaled,hNeutral,hUpper,hBudget,hPatch,hPaths,hCurrent,hCoordinate,
    hLowerShape,hGraphSlope,hCurrentPatch,hNew⟩

end EulerLean.Patch.HierarchyQuietSelectedStableRateC1
