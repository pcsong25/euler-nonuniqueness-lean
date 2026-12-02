import EulerLean.Patch.HierarchyMatchedLowerAlignedCenterC1
import EulerLean.Vortex.SourcePhaseProjection

/-! Actual proportional lower exterior phase projection, source47,53--54.
ONE aligned-center parent retains SAME G and all old outputs. The full real
phase difference is retained without a common local anchor or phase window. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerPhaseProjectionC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier CorrectedEnergyStatic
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

/-- OUTPUT only: actual triggered1-minus-quiet0 lower phase projections. -/
def LowerPhaseProjectionData (q L T κ Λ τStar Cphase:ℝ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  ∀t∈Icc (0:ℝ) T,(∀j:Fin n,t/Scales.tau q L j≤τStar)→
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let b:=fun h j l=>center (μ h j l t)
    let c:=fun h j=>HierarchyAlignedPositions.center b h j
    let Cc:=fun j=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
    let Dy:=fun j l=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 j l-
      HierarchyAlignedPositions.normalizedPosition q L b 1 j l‖
    let D:=fun (j:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
      (coefficients (weight (κ/4) 1)
        (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
         G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
    let e:=fun j:Fin n=>Cc j+Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
      (Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)
    let E:ℝ:=((Finset.univ:Finset (Fin n)).sup (fun j=>Real.toNNReal (e j)):NNReal)
    let B:=τ*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*
      (512*Cc j+128*Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
       67584*(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)))
    let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n ε (μ h) t
    let F:=fun h z=>(τ/d) • (U h (c h n+d • z)-U h (c h n))
    ∀p:Fin 2→FullChartSmooth.Parameters,
      (∀h,(p h).1∈smallSaddleBox)→(∀h,‖(p h).2.2‖≤1/16)→
      (∀h,CenteredChart.axesCLM (fun i=>center (density d 1 (μ h n i t)))=
        FullChartSmooth.inverseTuple (p h))→
      |SourcePhaseProjection.projected (p 1) (F 1)-SourcePhaseProjection.projected (p 0) (F 0)|≤
        Cphase*(32*τ*Scales.h L^Scales.beta q*‖p 1-p 0‖+B) ∧
      |SourcePhaseProjection.projected (p 1) (F 1)-SourcePhaseProjection.projected (p 0) (F 0)|≤
        Cphase*(32*τ*Scales.h L^Scales.beta q*‖p 1-p 0‖+
          135168*τ*Scales.h L^Scales.beta q*E)

theorem exists_constants {cGap σObs κ : ℝ} (hc : 0<cGap) (hc1 : cGap≤1)
    (hObs : 0<σObs) (hκ : 0<κ) (hκmax : κ≤1/4) :
    ∃Cphase:ℝ,0<Cphase ∧ ∃Cproj:ℝ,0<Cproj ∧ ∃Cp:ℝ,0<Cp ∧ ∃Cchart:ℝ,1≤Cchart ∧
    let R:=σObs/4
    let Ctotal:=(512/cGap^2)+(33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2
    let Ban:=16/cGap
    let M:=7*Ctotal*Ban
    ∃η₀∈Ioo (0:ℝ) (R/16),∃τStar>0,∃Λ>0,∃C≥1,∃J≥0,
      Λ*τStar≤κ/4 ∧
      ∀{H:Fin 2→ℝ}{T q L δ:ℝ}{n:ℕ}{N:Fin 2→ℕ},
      0<T→(∀b,T≤H b)→3≤q→Real.log 8≤L→Real.log 2≤3*Scales.alpha q*L→
      0≤δ→δ≤1/64→Scales.h L/2≤δ→(∀b,n≤N b)→(∀j:Fin n,Scales.eta q L j<η₀)→
      ∀(ε:Fin 4→ℝ),(∀j,|ε j|=1)→
      ∀{Ω:Fin 2→ℝ→Plane→ℝ}{Ω₀:Fin 2→Plane→ℝ}
        {X Y:Fin 2→ℝ→Plane→Plane},
      (∀b,Flow.IsInvertibleRegularLagrangianFlowOn (H b) (fun t=>canonicalVelocity (Ω b t)) (X b) (Y b))→
      (∀b,Flow.ExactTransportOn (H b) (Ω b) (Ω₀ b) (X b))→
      (∀b,MemLp (Ω₀ b) 1 volume)→(∀b,MemLp (Ω₀ b) ⊤ volume)→
      ∀(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
        (σ:Fin 2→ℝ→ℕ→ℝ),
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,cGap≤σ b t j)→
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,σ b t j≤1)→
      (∀b,∀t∈Icc (0:ℝ) T,∀j:Fin n,σ b t j=σObs)→
      (∀b,∀j≤N b,∀l,Flow.ExactTransportOn (H b) (μ b j l) (μ₀ b j l) (X b))→
      (∀b,Ω₀ b=ᵐ[volume] HierarchyVelocitySplitting.density q L (N b) ε (μ₀ b))→
      (∀b,∀j≤N b,∀l,MemLp (μ₀ b j l) 1 volume)→
      (∀b,∀j≤N b,∀l,MemLp (μ₀ b j l) ⊤ volume)→
      (∀b,∀j≤N b,∀l,∀ᵐy∂(volume:Measure Plane),0≤μ₀ b j l y)→
      (∀b,∀j≤N b,∀l,(∫y:Plane,μ₀ b j l y)=1)→
      (∀b,∀j≤N b,∀l,HasCompactSupport (μ₀ b j l))→
      (∀b,∀j≤N b,∀l,AEStronglyMeasurable (Function.uncurry (μ b j l))
        (((volume:Measure ℝ).restrict (Icc 0 (H b))).prod (volume:Measure Plane)))→
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,∀l:Fin 4,∀v∈Finset.univ.erase l,
        σ b t j*Scales.d q L j≤‖centroid (μ b j l) t-centroid (μ b j v) t‖)→
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,∀l,∀ᵐy∂(volume:Measure Plane),
        y∉Metric.closedBall (TransportedCanonicalReference.reference (H b) (Ω b) t+(Scales.R L j:Plane))
          (δ*Scales.R L j)→μ b j l t y=0)→
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,∀l,∀ᵐy∂(volume:Measure Plane),
        y∉Metric.closedBall (centroid (μ b j l) t) (σ b t j*Scales.d q L j/32)→μ b j l t y=0)→
      ∀(b₀:Fin 2→Fin n→Fin 4→Plane),
      (∀b,∀j:Fin n,∀l,μ₀ b j l=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L j) (b₀ b j l))→
      ∃G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ,
        (∀(j:Fin n)(l:Fin 4),DonorData (q:=q) (L:=L) (T:=T) (κ:=κ) (Λ:=Λ) (J:=J) (R:=R)
          (M:=M) (C:=C) (τStar:=τStar) hκ N ε μ j l (G j l)) ∧
        (∀(j:Fin n)(l:Fin 4),PhysicalDonorData q L T κ Λ R C τStar N ε μ j l (G j l)) ∧
        (∀(k:Fin n)(i:Fin 4),∀t∈Icc (0:ℝ) T,
          (∀j:Fin n,t/Scales.tau q L j≤τStar)→
        ReceiverBound q L κ Λ σObs ε μ G k i t) ∧
        (∀(j:Fin n)(l:Fin 4),CentroidRemainderData q L T κ Λ R M C τStar N ε μ Ω j l (G j l)) ∧
        (∀j:Fin n,PointCovarianceData q L T κ Λ σObs τStar ε μ j (G j)) ∧
        (∀j:Fin n,PointRemainderData q L T κ Λ R M C σObs τStar N ε μ j (G j)) ∧
        (∀j:Fin n,ProjectedPatchData q L T κ Λ R M C σObs τStar Cchart N ε μ j (G j)) ∧
        (∀j:Fin n,ObserverIncrementData q L T κ Λ τStar ε μ j (G j)) ∧
        MeanIncrementData q L T κ Λ τStar ε μ n G ∧
        MeanPointData q L T κ Λ τStar ε μ n G ∧
        MeanBallDerivativeData q L T κ Λ τStar ε μ n G ∧
        MeanShapeCorrectionData q L T κ Λ τStar ε μ n G ∧
        MeanShapeSumData q L T κ Λ τStar ε μ n G ∧
        (∀j:Fin n,MeanPointRemainderData q L T κ Λ R M C σObs τStar N ε μ j (G j)) ∧
        (∀k:Fin n,ReducedMeanDifferenceData q L T κ Λ R M C σObs τStar Cp N ε μ n k (G k)) ∧
        MeanPointGroupData q L T κ Λ τStar ε μ n G ∧
        (∀k:Fin n,MeanRemainderWeightsData q L T κ Λ R M C σObs τStar N ε μ n k (G k)) ∧
        FullGradientCouplingData q L T κ Λ σObs τStar N ε μ n G ∧
        NeutralTailCouplingData q L T κ Λ σObs τStar N ε μ n G ∧
        CenteredLowerFieldData q L T κ Λ τStar Cproj ε μ n G ∧
        GraphCouplingData q L T κ Λ σObs τStar C N ε μ n G ∧
        GraphMaximumData q L T κ Λ σObs τStar C N ε μ n G  ∧
        CenteredPositionData q L T κ Λ R M C σObs τStar N ε μ n G ∧
        AlignedCenterData cGap q L T κ Λ R M C σObs τStar Cp N ε μ n G ∧
        LowerPhaseProjectionData q L T κ Λ τStar Cphase ε μ n G :=by
  obtain ⟨Cphase,hCphase,hProject⟩:=SourcePhaseProjection.exists_bound
  obtain ⟨Cproj,hCproj,Cp,hCp,Cchart,hCchart,hChoose⟩:=
    HierarchyMatchedLowerAlignedCenterC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨Cphase,hCphase,Cproj,hCproj,Cp,hCp,Cchart,hCchart,?_⟩
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,hSelect⟩:=hChoose
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,
      hBall,hShape,hShapeSum,hMeanRemainder,hReduced,hGroup,hWeights,hFull,hTail,hCentered,hGraph,hMax,hPosition,hAligned⟩:=
    hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
      hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
      hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,
    hBall,hShape,hShapeSum,hMeanRemainder,hReduced,hGroup,hWeights,hFull,hTail,hCentered,hGraph,hMax,hPosition,hAligned,?_⟩
  dsimp only [LowerPhaseProjectionData]
  intro t ht hClock
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let b:=fun h j l=>center (μ h j l t)
  let c:=fun h j=>HierarchyAlignedPositions.center b h j
  let Cc:=fun j=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
  let Dy:=fun j l=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 j l-
    HierarchyAlignedPositions.normalizedPosition q L b 1 j l‖
  let D:=fun (j:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let e:=fun j:Fin n=>Cc j+Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
    (Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)
  let E:ℝ:=((Finset.univ:Finset (Fin n)).sup (fun j=>Real.toNNReal (e j)):NNReal)
  let B:=τ*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*
    (512*Cc j+128*Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
     67584*(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)))
  let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n ε (μ h) t
  let F:=fun h z=>(τ/d) • (U h (c h n+d • z)-U h (c h n))
  obtain ⟨hMom,hZero,hFD,hDiff,hError,hB0,hWeighted,hMaximal,hEmpty,hOldProjection⟩:=hCentered t ht hClock
  intro p hp hξ _hChart
  have hh:=hProject (p 0) (p 1) (F 0) (F 1) (32*τ*Scales.h L^Scales.beta q) B
    (hp 0) (hp 1) (hξ 0) (hξ 1)
    (fun z hz=>(hFD 0 z hz).1) (fun z hz=>(hFD 0 z hz).2)
    (fun z hz=>(hDiff z hz).1) (fun z hz=>(hDiff z hz).2)
  have hRaw:|SourcePhaseProjection.projected (p 1) (F 1)-SourcePhaseProjection.projected (p 0) (F 0)|≤
      Cphase*(32*τ*Scales.h L^Scales.beta q*‖p 1-p 0‖+B):=by
    calc
      _=|SourcePhaseProjection.projected (p 0) (F 0)-SourcePhaseProjection.projected (p 1) (F 1)|:=abs_sub_comm _ _
      _≤Cphase*(32*τ*Scales.h L^Scales.beta q*‖p 0-p 1‖+B):=hh
      _=Cphase*(32*τ*Scales.h L^Scales.beta q*‖p 1-p 0‖+B):=by rw [norm_sub_rev]
  exact ⟨hRaw,hRaw.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hMaximal) hCphase.le)⟩

end EulerLean.Patch.HierarchyMatchedLowerPhaseProjectionC1
