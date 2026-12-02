import EulerLean.Patch.HierarchyMatchedLowerCenteredPositionC1
import EulerLean.Patch.HierarchyAlignedCenterPartitionC1
import EulerLean.Patch.HierarchyFineReducedMeanDifferenceC1
import EulerLean.Patch.HierarchyNthSourceCentroidAverageC1
import EulerLean.Patch.HierarchyUpperTailCentroidAverage

/-! Actual quantitative aligned-center row, source50--51. ONE929/SAMEG.
The literal lower/fine reduced means, BOTH observing shapes and OWN tails remain. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerAlignedCenterC1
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
/-- OUTPUT only: actual aligned-center jets and the literal coupled quantitative row. -/
def AlignedCenterData (cGap q L T κ Λ R M C σObs τStar Cp:ℝ) (N:Fin 2→ℕ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop :=
  let b:=fun h m i t=>center (μ h m i t)
  let c:=fun h m t=>SourceRigidResidual.mean (fun i=>b h m i t)
  let v:=fun h m t=>deriv (c h m) t
  let u:=fun h j t=>HierarchyVelocitySplitting.configuration q L ε (fun m i=>μ h m i t) j
  let A:=fun h m j t=>SourceRigidResidual.mean (fun i=>u h j t (b h m i t))
  let Eobs:=fun h m j t=>A h m j t-u h j t (c h m t)
  let remote:=fun h m t=>HierarchyExteriorFiniteGradient.field q L (N h) m ε (fun j l=>μ h j l t)
  let w:=fun h m t=>v h m t-SourceRigidResidual.mean (fun i=>remote h m t (b h m i t))
  let Y:=fun h m t=>HierarchyAlignedPositions.normalizedPosition q L (fun h m i=>b h m i t) h m
  let Cc:=fun j t=>‖HierarchyAlignedPositions.alignedCenterDifference L (fun h m i=>b h m i t) n j‖
  let Dy:=fun j i t=>‖Y 0 j t i-Y 1 j t i‖
  let D:=fun (j:Fin n) l t=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  ε=ConfigurationField.strength→∀k:Fin n,∀t∈Ioo (0:ℝ) T,
    (∀j:Fin n,t/Scales.tau q L j≤τStar)→
    ∀pk pn:Fin 2→FullChartSmooth.Parameters,
    (∀h,(pk h).1∈smallSaddleBox)→(∀h,‖(pk h).2.2‖≤1/16)→
    (∀h,CenteredChart.axesCLM (fun i=>center (density (Scales.d q L k) 1 (μ h k i t)))=
      FullChartSmooth.inverseTuple (pk h))→
    (∀h,(pn h).1∈smallSaddleBox)→(∀h,‖(pn h).2.2‖≤1/16)→
    (∀h,CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
      FullChartSmooth.inverseTuple (pn h))→
    let d:=Scales.d q L k
    let τ:=Scales.tau q L k
    let τn:=Scales.tau q L n
    let η:=Scales.eta q L k
    let a:=Scales.a q L k
    let Rk:=Scales.R L k
    let ell:=σObs*d/2
    let W:=fun h i s=>HierarchyVelocitySplitting.nonself q L (N h) k i ε (fun j l=>μ h j l s)
    let Aki:=fun i=>TranslatedGradientDifference.norm (d*R) (W 0 i) (W 1 i) (b 0 k i) (b 1 k i) t
    let Lobs:=fun i=>C*η^2*((d/τ)*M*D k i t+d*η^2*Aki i)
    let Lcomp:=fun i l=>|Scales.Gamma q L k*ε l| *((4224*a^2/ell^3)*D k l t+
      (384*a^2/ell^4)*‖(b 0 k i t-b 0 k l t)-(b 1 k i t-b 1 k l t)‖)
    let BredK:=Cp*((τn/τ)*(d/Rk))*(‖(pk 1).2.2-(pk 0).2.2‖+‖(pk 0).2.2‖*
      ‖SourceQuadraticOffsetDifference.shapeCoordinates (pk 1)-
        SourceQuadraticOffsetDifference.shapeCoordinates (pk 0)‖)+
      (τn/Rk)*(((∑i:Fin 4,Lobs i)+∑i:Fin 4,∑l∈Finset.univ.erase i,Lcomp i l)/4)
    let α:=fun h=>CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))
    let Vn:=HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
    let Cgap:=HierarchyCentroidAverage.hessianConstant cGap/4+12/cGap^3
    let BredN:=(Scales.d q L n/Rk)*(8*‖(α 1).2-(α 0).2‖+32*‖(α 0).2‖*
      (‖(α 1).1.1-(α 0).1.1‖+‖(α 1).1.2-(α 0).1.2‖))+
      Cgap*(Scales.eta q L n)^2*(Scales.d q L n/Rk)*Vn
    let e:=fun j:Fin n=>Cc j t+Scales.positionRatio q L j*(∑i:Fin 4,Dy j i t)+
      (Scales.a q L j/Scales.R L j)^2*(∑i:Fin 4,D j i t)
    let Bpoint:=τn*∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*(192*Cc k t+135168*e j)
    let elljm:=fun (j:Fin n) m=>max (Scales.R L m) (Scales.R L j)/2
    let Hdelta:=fun (j:Fin n) m l=>Scales.Gamma q L j*((96/(elljm j m)^4)*
      (Scales.R L m*Cc m t+Scales.R L j*Cc j t+Scales.d q L j*Dy j l t)+
      (8448*(Scales.a q L j)^2/(elljm j m)^5)*D j l t)
    let Bshape:=fun (j:Fin n) m=>4*((2*Scales.Gamma q L j/(elljm j m)^3)*(Scales.d q L m)^2*2*
      ‖Y 1 m t-Y 0 m t‖)+(∑l:Fin 4,Hdelta j m l)*(Scales.d q L m)^2*
        (∑i:Fin 4,‖Y 0 m t i‖^2)/4
    let BshapeSum:=(τn/Rk)*((∑j∈Finset.univ.erase k,Bshape j k)+(∑j:Fin n,Bshape j n))
    let Bfine:=160*τn*Scales.h L^Scales.beta q*Cc k t+
      8*τn*Scales.h L^Scales.beta q*‖Y 1 k t-Y 0 k t‖+
      10*Scales.positionRatio q L n^3*(∑i:Fin 4,Dy n i t)+480*(Scales.eta q L n)^2*Vn
    let omega:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*ConfigurationField.strength i)
      (fun i=>μ h j i t)
    let impulse:=fun h j=>∫x:Plane,omega h j x • x
    let cost:=fun h j=>‖GeneralPairs.d₁ (b h j · t)‖*
      (‖GeneralPairs.m₁ (b h j · t)-c h j t‖+‖GeneralPairs.d₁ (b h j · t)‖)+
      ‖GeneralPairs.d₂ (b h j · t)‖*(‖GeneralPairs.m₂ (b h j · t)-c h j t‖+‖GeneralPairs.d₂ (b h j · t)‖)+
      ∑i:Fin 4,variance (μ h j i t)
    let tailBudget:=fun h=>8*(τn/(Scales.R L n)^3)*(∑j∈Finset.Ico (n+1) (N h+1),‖impulse h j‖)+
      32*(τn/(Scales.R L n)^4)*(∑j∈Finset.Ico (n+1) (N h+1),Scales.Gamma q L j*cost h j)
    let upper:=fun h=>HierarchyNormalizedRemoteSplit.upper q L (N h) n ε (μ h) t
    let P:=fun h=>(∑j∈Finset.univ.erase k,(u h j t (c h k t)-u h j t (c h n t)))-u h k t (c h n t)
    let S:=fun h=>(∑j∈Finset.univ.erase k,(Eobs h k j t-Eobs h n j t))-Eobs h n k t
    let tail:=fun h=>SourceRigidResidual.mean (fun i=>upper h (b h k i t))-
      SourceRigidResidual.mean (fun i=>upper h (b h n i t))
    let Z:=fun h=>w h k t-w h n t+P h+S h+A h k n t+tail h
    let r:=fun s=>HierarchyAlignedPositions.alignedCenterDifference L (fun h m i=>b h m i s) n k
    (∀h,∀m:ℕ,m=k∨m=n→∀i:Fin 4,
      Integrable (fun x:Plane=>μ h m i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L m) 1 (μ h m i t) x • x) volume ∧
      center (density (Scales.d q L m) 1 (μ h m i t))=(Scales.d q L m)⁻¹ • b h m i t ∧
      ‖Y h m t i‖≤2) ∧
    (∀h,v h k t-v h n t=Z h) ∧
    HasDerivAt r (Rk⁻¹ • (Z 0-Z 1)) t ∧
    HasDerivAt (fun s=>r (τn*s)) ((τn/Rk) • (Z 0-Z 1)) (t/τn) ∧
    ‖(τn/Rk) • (Z 0-Z 1)‖≤BredK+BredN+Bpoint+BshapeSum+Bfine+tailBudget 0+tailBudget 1

theorem exists_constants {cGap σObs κ : ℝ} (hc : 0<cGap) (hc1 : cGap≤1)
    (hObs : 0<σObs) (hκ : 0<κ) (hκmax : κ≤1/4) :
    ∃Cproj:ℝ,0<Cproj ∧ ∃Cp:ℝ,0<Cp ∧ ∃Cchart:ℝ,1≤Cchart ∧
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
        AlignedCenterData cGap q L T κ Λ R M C σObs τStar Cp N ε μ n G :=by
  obtain ⟨Cproj,hCproj,Cp,hCp,Cchart,hCchart,hChoose⟩:=
    HierarchyMatchedLowerCenteredPositionC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨Cproj,hCproj,Cp,hCp,Cchart,hCchart,?_⟩
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,hSelect⟩:=hChoose
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,
      hBall,hShape,hShapeSum,hMeanRemainder,hReduced,hGroup,hWeights,hFull,hTail,hCentered,hGraph,hMax,hPosition⟩:=
    hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
      hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
      hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,
    hBall,hShape,hShapeSum,hMeanRemainder,hReduced,hGroup,hWeights,hFull,hTail,hCentered,hGraph,hMax,hPosition,?_⟩
  dsimp only [AlignedCenterData]
  intro hSigns k t ht hClock pk pn hpk hξk hChartK hpn hξn hChartN
  let R:=σObs/4
  let M:=7*((512/cGap^2)+(33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2)*(16/cGap)
  let b:=fun h m i t=>center (μ h m i t)
  let c:=fun h m t=>SourceRigidResidual.mean (fun i=>b h m i t)
  let v:=fun h m t=>deriv (c h m) t
  let u:=fun h j t=>HierarchyVelocitySplitting.configuration q L ε (fun m i=>μ h m i t) j
  let A:=fun h m j t=>SourceRigidResidual.mean (fun i=>u h j t (b h m i t))
  let Eobs:=fun h m j t=>A h m j t-u h j t (c h m t)
  let remote:=fun h m t=>HierarchyExteriorFiniteGradient.field q L (N h) m ε (fun j l=>μ h j l t)
  let w:=fun h m t=>v h m t-SourceRigidResidual.mean (fun i=>remote h m t (b h m i t))
  let Y:=fun h m t=>HierarchyAlignedPositions.normalizedPosition q L (fun h m i=>b h m i t) h m
  let Cc:=fun j t=>‖HierarchyAlignedPositions.alignedCenterDifference L (fun h m i=>b h m i t) n j‖
  let Dy:=fun j i t=>‖Y 0 j t i-Y 1 j t i‖
  let D:=fun (j:Fin n) l t=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let d:=Scales.d q L k
  let τ:=Scales.tau q L k
  let τn:=Scales.tau q L n
  let η:=Scales.eta q L k
  let a:=Scales.a q L k
  let Rk:=Scales.R L k
  let ell:=σObs*d/2
  let W:=fun h i s=>HierarchyVelocitySplitting.nonself q L (N h) k i ε (fun j l=>μ h j l s)
  let Aki:=fun i=>TranslatedGradientDifference.norm (d*R) (W 0 i) (W 1 i) (b 0 k i) (b 1 k i) t
  let Lobs:=fun i=>C*η^2*((d/τ)*M*D k i t+d*η^2*Aki i)
  let Lcomp:=fun i l=>|Scales.Gamma q L k*ε l| *((4224*a^2/ell^3)*D k l t+
    (384*a^2/ell^4)*‖(b 0 k i t-b 0 k l t)-(b 1 k i t-b 1 k l t)‖)
  let BredK:=Cp*((τn/τ)*(d/Rk))*(‖(pk 1).2.2-(pk 0).2.2‖+‖(pk 0).2.2‖*
    ‖SourceQuadraticOffsetDifference.shapeCoordinates (pk 1)-
      SourceQuadraticOffsetDifference.shapeCoordinates (pk 0)‖)+
    (τn/Rk)*(((∑i:Fin 4,Lobs i)+∑i:Fin 4,∑l∈Finset.univ.erase i,Lcomp i l)/4)
  let α:=fun h=>CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))
  let Vn:=HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let Cgap:=HierarchyCentroidAverage.hessianConstant cGap/4+12/cGap^3
  let BredN:=(Scales.d q L n/Rk)*(8*‖(α 1).2-(α 0).2‖+32*‖(α 0).2‖*
    (‖(α 1).1.1-(α 0).1.1‖+‖(α 1).1.2-(α 0).1.2‖))+
    Cgap*(Scales.eta q L n)^2*(Scales.d q L n/Rk)*Vn
  let e:=fun j:Fin n=>Cc j t+Scales.positionRatio q L j*(∑i:Fin 4,Dy j i t)+
    (Scales.a q L j/Scales.R L j)^2*(∑i:Fin 4,D j i t)
  let Bpoint:=τn*∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*(192*Cc k t+135168*e j)
  let elljm:=fun (j:Fin n) m=>max (Scales.R L m) (Scales.R L j)/2
  let Hdelta:=fun (j:Fin n) m l=>Scales.Gamma q L j*((96/(elljm j m)^4)*
    (Scales.R L m*Cc m t+Scales.R L j*Cc j t+Scales.d q L j*Dy j l t)+
    (8448*(Scales.a q L j)^2/(elljm j m)^5)*D j l t)
  let Bshape:=fun (j:Fin n) m=>4*((2*Scales.Gamma q L j/(elljm j m)^3)*(Scales.d q L m)^2*2*
    ‖Y 1 m t-Y 0 m t‖)+(∑l:Fin 4,Hdelta j m l)*(Scales.d q L m)^2*
      (∑i:Fin 4,‖Y 0 m t i‖^2)/4
  let BshapeSum:=(τn/Rk)*((∑j∈Finset.univ.erase k,Bshape j k)+(∑j:Fin n,Bshape j n))
  let Bfine:=160*τn*Scales.h L^Scales.beta q*Cc k t+
    8*τn*Scales.h L^Scales.beta q*‖Y 1 k t-Y 0 k t‖+
    10*Scales.positionRatio q L n^3*(∑i:Fin 4,Dy n i t)+480*(Scales.eta q L n)^2*Vn
  let omega:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*ConfigurationField.strength i)
    (fun i=>μ h j i t)
  let impulse:=fun h j=>∫x:Plane,omega h j x • x
  let cost:=fun h j=>‖GeneralPairs.d₁ (b h j · t)‖*
    (‖GeneralPairs.m₁ (b h j · t)-c h j t‖+‖GeneralPairs.d₁ (b h j · t)‖)+
    ‖GeneralPairs.d₂ (b h j · t)‖*(‖GeneralPairs.m₂ (b h j · t)-c h j t‖+‖GeneralPairs.d₂ (b h j · t)‖)+
    ∑i:Fin 4,variance (μ h j i t)
  let tailBudget:=fun h=>8*(τn/(Scales.R L n)^3)*(∑j∈Finset.Ico (n+1) (N h+1),‖impulse h j‖)+
    32*(τn/(Scales.R L n)^4)*(∑j∈Finset.Ico (n+1) (N h+1),Scales.Gamma q L j*cost h j)
  let upper:=fun h=>HierarchyNormalizedRemoteSplit.upper q L (N h) n ε (μ h) t
  let P:=fun h=>(∑j∈Finset.univ.erase k,(u h j t (c h k t)-u h j t (c h n t)))-u h k t (c h n t)
  let S:=fun h=>(∑j∈Finset.univ.erase k,(Eobs h k j t-Eobs h n j t))-Eobs h n k t
  let tail:=fun h=>SourceRigidResidual.mean (fun i=>upper h (b h k i t))-
    SourceRigidResidual.mean (fun i=>upper h (b h n i t))
  let Z:=fun h=>w h k t-w h n t+P h+S h+A h k n t+tail h
  let r:=fun s=>HierarchyAlignedPositions.alignedCenterDifference L (fun h m i=>b h m i s) n k
  have htC:t∈Icc (0:ℝ) T:=Ioo_subset_Icc_self ht
  have htH (h:Fin 2):t∈Icc (0:ℝ) (H h):=⟨ht.1.le,ht.2.le.trans (hTH h)⟩
  have hkN (h:Fin 2):(k:ℕ)≤N h:=k.isLt.le.trans (hnN h)
  let ZZ:=fun h=>TransportedCanonicalReference.reference (H h) (Ω h) t
  have hUpper (h:Fin 2):=HierarchyUpperTailCentroidAverage.bound (q:=q) hL hδ hδmax k.isLt
    (hnN h) (hflow h) (μ h) (μ0 h) (htr h) (h1 h) (hTop h) (hpos h) (hmass h)
    t (htH h) (ZZ h) (fun m hm i=>hcarrier h t htC m hm i)
  have hBox (p:FullChartSmooth.Parameters) (hp:p.1∈smallSaddleBox):
      |p.1.1-1|≤1/16 ∧ |p.1.2.1|≤1/16 ∧ |p.1.2.2|≤1/16:=by
    refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;>
      linarith only [hp.1.1,hp.1.2,hp.2.1.1,hp.2.1.2,hp.2.2.1,hp.2.2.2]
  have hRadiusK (h:Fin 2):=SourceChartPhysicalRadiusC1.bound_at (Scales.d_pos q L k)
    (fun i=>μ h k i t) (fun i=>(hUpper h).1 k (hkN h) i |>.2.1)
    (fun i=>b h k i t) (fun _=>σ h t k*Scales.d q L k/32)
    (fun i=>hLocal h t htC k (hkN h) i)
    (hBox (pk h) (hpk h)).1 (hBox (pk h) (hpk h)).2.1 (hBox (pk h) (hpk h)).2.2
    (hξk h) (hChartK h)
  have hRadiusN (h:Fin 2):=SourceChartPhysicalRadiusC1.bound_at (Scales.d_pos q L n)
    (fun i=>μ h n i t) (fun i=>(hUpper h).1 n (hnN h) i |>.2.1)
    (fun i=>b h n i t) (fun _=>σ h t n*Scales.d q L n/32)
    (fun i=>hLocal h t htC n (hnN h) i)
    (hBox (pn h) (hpn h)).1 (hBox (pn h) (hpn h)).2.1 (hBox (pn h) (hpn h)).2.2
    (hξn h) (hChartN h)
  have hMomBoth:∀h,∀m:ℕ,m=k∨m=n→∀i:Fin 4,
      Integrable (fun x:Plane=>μ h m i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L m) 1 (μ h m i t) x • x) volume ∧
      center (density (Scales.d q L m) 1 (μ h m i t))=(Scales.d q L m)⁻¹ • b h m i t ∧
      ‖Y h m t i‖≤2:=by
    intro h m hm i
    have hBase:(∀i:Fin 4,Integrable (fun x:Plane=>μ h m i t x • x) volume ∧
        Integrable (fun x:Plane=>density (Scales.d q L m) 1 (μ h m i t) x • x) volume ∧
        center (density (Scales.d q L m) 1 (μ h m i t))=(Scales.d q L m)⁻¹ • b h m i t) ∧
        ∀i:Fin 4,‖b h m i t-c h m t‖≤2*Scales.d q L m:=by
      rcases hm with rfl|rfl
      · exact hRadiusK h
      · exact hRadiusN h
    refine ⟨(hBase.1 i).1,(hBase.1 i).2.1,(hBase.1 i).2.2,?_⟩
    change ‖(Scales.d q L m)⁻¹ • (b h m i t-c h m t)‖≤2
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Scales.d_pos q L m).le)]
    exact (mul_le_mul_of_nonneg_left (hBase.2 i)
      (inv_nonneg.mpr (Scales.d_pos q L m).le)).trans_eq (by field_simp [(Scales.d_pos q L m).ne'])
  have hSumLift (f:ℕ→Plane):(∑j∈(Finset.range n).erase k.val,f j)=
      ∑j∈Finset.univ.erase k,f j:=by
    rw [Finset.sum_erase_eq_sub (Finset.mem_range.mpr k.isLt),
      Finset.sum_erase_eq_sub (Finset.mem_univ k),←Fin.sum_univ_eq_sum_range]
  have hPart:=HierarchyAlignedCenterPartitionC1.source_data hT hTH k.isLt hnN ε
    hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hCS hμ t ht
  have hPartition (h:Fin 2):v h k t-v h n t=Z h:=by
    simpa only [hSumLift,b,c,v,w,Z,P,S,A,Eobs,u,remote,upper,tail,
      HierarchyExteriorFiniteGradient.field,HierarchyVelocitySplitting.configuration,
      HierarchyNormalizedRemoteSplit.upper,r,Rk,τn,
      TransportMoment.centroid,CorrectedEnergyStatic.center] using hPart.2.2.1 h
  have hPhysical:HasDerivAt r (Rk⁻¹ • (Z 0-Z 1)) t:=by
    simpa only [hSumLift,b,c,v,w,Z,P,S,A,Eobs,u,remote,upper,tail,
      HierarchyExteriorFiniteGradient.field,HierarchyVelocitySplitting.configuration,
      HierarchyNormalizedRemoteSplit.upper,r,Rk,τn,
      TransportMoment.centroid,CorrectedEnergyStatic.center] using hPart.2.2.2.1
  have hNative:HasDerivAt (fun s=>r (τn*s)) ((τn/Rk) • (Z 0-Z 1)) (t/τn):=by
    simpa only [hSumLift,b,c,v,w,Z,P,S,A,Eobs,u,remote,upper,tail,
      HierarchyExteriorFiniteGradient.field,HierarchyVelocitySplitting.configuration,
      HierarchyNormalizedRemoteSplit.upper,r,Rk,τn,
      TransportMoment.centroid,CorrectedEnergyStatic.center] using hPart.2.2.2.2
  have hRedK:(τn/Rk)*‖w 0 k t-w 1 k t‖≤BredK:=
    ((hReduced k) hSigns t ht (hClock k) pk hpk hξk hChartK).2
  have htI (h:Fin 2):t∈Ioo (0:ℝ) (H h):=⟨ht.1,ht.2.trans_le (hTH h)⟩
  have hFineSep (h:Fin 2) (i l:Fin 4) (hli:l≠i):
      σ h t n*Scales.d q L n≤‖center (μ h n i t)-center (μ h n l t)‖:=by
    simpa only [TransportMoment.centroid,CorrectedEnergyStatic.center] using
      hsep h t htC n (hnN h) i l (Finset.mem_erase.mpr ⟨hli,Finset.mem_univ l⟩)
  have hFineLocal (h:Fin 2) (i:Fin 4):∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (center (μ h n i t)) (σ h t n*Scales.d q L n/32)→μ h n i t x=0:=by
    simpa only [TransportMoment.centroid,CorrectedEnergyStatic.center] using hLocal h t htC n (hnN h) i
  have hFineGap (h:Fin 2):3/4≤‖(α h).1.1-(α h).1.2‖ ∧ 3/4≤‖(α h).1.1+(α h).1.2‖:=by
    dsimp only [α]
    rw [hChartN h]
    exact OffsetErrors.source_box_separation (pn h) (hpn h)
  have hFineOffset (h:Fin 2):‖(α h).2‖≤1/16:=by
    dsimp only [α]
    rw [hChartN h]
    exact hξn h
  have hFineReduced:=HierarchyFineReducedMeanDifferenceC1.at_time hq hL hScale hδmax hMargin hc
    (fun h=>σ h t n) (fun h=>hσ h t htC n (hnN h)) (fun h=>hσhi h t htC n (hnN h)) hnN ε hε
    hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hpos hmass hCS hμ t htI ZZ
    (fun h m hm i=>hcarrier h t htC m hm i) hFineSep hFineLocal hSigns hFineGap hFineOffset
  have hRedN:(τn/Rk)*‖w 0 n t-w 1 n t‖≤BredN:=hFineReduced.2.2 k
  have hPoint:(τn/Rk)*‖P 0-P 1‖≤Bpoint:=(hGroup k t htC hClock).2.1
  have hShapeK (j:Fin n) (hjk:j≠k):‖Eobs 0 k j t-Eobs 1 k j t‖≤Bshape j k:=by
    have hh:=(hShapeSum j k k.isLt.le (Fin.val_ne_of_ne hjk).symm t htC (hClock j)
      pk hpk hξk hChartK).2.1
    rw [norm_sub_rev (Eobs 0 k j t) (Eobs 1 k j t)]
    exact hh
  have hShapeN (j:Fin n):‖Eobs 0 n j t-Eobs 1 n j t‖≤Bshape j n:=by
    have hh:=(hShapeSum j n le_rfl j.isLt.ne.symm t htC (hClock j)
      pn hpn hξn hChartN).2.1
    rw [norm_sub_rev (Eobs 0 n j t) (Eobs 1 n j t)]
    exact hh
  have hShapePartition (a b:Fin n→Plane):
      (∑j∈Finset.univ.erase k,(a j-b j))-b k=(∑j∈Finset.univ.erase k,a j)-(∑j:Fin n,b j):=by
    rw [Finset.sum_sub_distrib,sub_sub,Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  have hSIdentity:S 0-S 1=(∑j∈Finset.univ.erase k,(Eobs 0 k j t-Eobs 1 k j t))-
      (∑j:Fin n,(Eobs 0 n j t-Eobs 1 n j t)):=by
    dsimp only [S]
    rw [hShapePartition,hShapePartition,sub_sub_sub_comm,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  have hShapeBound:(τn/Rk)*‖S 0-S 1‖≤BshapeSum:=by
    rw [hSIdentity]
    have hb:‖(∑j∈Finset.univ.erase k,(Eobs 0 k j t-Eobs 1 k j t))-
        (∑j:Fin n,(Eobs 0 n j t-Eobs 1 n j t))‖≤
        (∑j∈Finset.univ.erase k,Bshape j k)+(∑j:Fin n,Bshape j n):=by
      apply (norm_sub_le _ _).trans
      apply add_le_add
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum
          (fun j hj=>hShapeK j (Finset.mem_erase.mp hj).1))
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>hShapeN j))
    exact mul_le_mul_of_nonneg_left hb (div_pos (Scales.tau_pos q L n) (Scales.R_pos L k)).le
  have hδpos:0<δ:=(half_pos (Scales.h_pos L)).trans_le hMargin
  have hFineData:=HierarchyNthSourceCentroidAverageC1.at_time hq hL hScale hδpos hδmax hMargin k.isLt hnN
    hflow μ μ0 htr h1 hTop hpos hmass t htH ZZ (fun h m hm i=>hcarrier h t htC m hm i)
    pk hpk hξk hChartK
  have hFine:(τn/Rk)*‖A 0 k n t-A 1 k n t‖≤Bfine:=by
    have he:HierarchyAlignedSourceQuantitiesC1.configuration μ t=(fun h m i=>b h m i t):=rfl
    have hh:=hFineData.2.2.2.2.2
    dsimp only at hh
    rw [he] at hh
    simpa only [A,u,hSigns,Bfine,Cc,Y,Dy,τn,Rk,b,Vn] using hh
  have hTailBound (h:Fin 2):(τn/Rk)*‖tail h‖≤tailBudget h:=by
    simpa only [tail,upper,hSigns,tailBudget,τn,Rk,impulse,omega,cost,b,c] using (hUpper h).2.2.2
  have hZIdentity:Z 0-Z 1=((w 0 k t-w 1 k t)-(w 0 n t-w 1 n t))+
      (P 0-P 1)+(S 0-S 1)+(A 0 k n t-A 1 k n t)+(tail 0-tail 1):=by
    dsimp only [Z]
    simp only [add_sub_add_comm]
    rw [sub_sub_sub_comm]
  have hTriangle (a b c d e f g:Plane):‖(a-b)+c+d+e+(f-g)‖≤
      (‖a‖+‖b‖)+‖c‖+‖d‖+‖e‖+(‖f‖+‖g‖):=by
    apply (norm_add_le _ _).trans
    apply add_le_add
    · apply (norm_add_le _ _).trans
      apply add_le_add _ le_rfl
      apply (norm_add_le _ _).trans
      apply add_le_add _ le_rfl
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    · exact norm_sub_le _ _
  refine ⟨hMomBoth,hPartition,hPhysical,hNative,?_⟩
  change ‖(τn/Rk) • (Z 0-Z 1)‖≤BredK+BredN+Bpoint+BshapeSum+Bfine+tailBudget 0+tailBudget 1
  rw [norm_smul,Real.norm_of_nonneg (div_pos (Scales.tau_pos q L n) (Scales.R_pos L k)).le,hZIdentity]
  calc
    _≤(τn/Rk)*((‖w 0 k t-w 1 k t‖+‖w 0 n t-w 1 n t‖)+‖P 0-P 1‖+
        ‖S 0-S 1‖+‖A 0 k n t-A 1 k n t‖+(‖tail 0‖+‖tail 1‖)):=
      mul_le_mul_of_nonneg_left (hTriangle _ _ _ _ _ _ _)
        (div_pos (Scales.tau_pos q L n) (Scales.R_pos L k)).le
    _≤_:=by linarith only [hRedK,hRedN,hPoint,hShapeBound,hFine,hTailBound 0,hTailBound 1]


end EulerLean.Patch.HierarchyMatchedLowerAlignedCenterC1
