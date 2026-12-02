import EulerLean.Patch.HierarchyMatchedLowerCoordinateComparisonC1

/-! Actual lower phase projection paid by the SAME graph coordinate maximum. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerCoordinatePhaseC1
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

open HierarchyMatchedLowerPhaseProjectionC1 FullChartSmooth ConfigurationField

open HierarchyMatchedLowerPhaseProjectionC1 HierarchyMatchedLowerPhasePatchC1

open HierarchyMatchedLowerCoordinateComparisonC1

/-- Explicit after SAME Cy/Cphase and before the technical constants. -/
def comparisonConstant (Cy Cphase:ℝ):ℝ:=Cphase*(32+135168*(5+4*Cy))

/-- OUTPUT only: actual moments first, then literal coordinate payment. -/
def LowerCoordinatePhaseData (q L T κ Λ τStar Cy Cphase Ccompare:ℝ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  ∀t∈Icc (0:ℝ) T,(∀j:Fin n,t/Scales.tau q L j≤τStar)→
    (∀h (j:Fin n) i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ h j i t) x • x) volume ∧
      center (density (Scales.d q L j) 1 (μ h j i t))=(Scales.d q L j)⁻¹ • center (μ h j i t)) ∧
    (∀h i,Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L n) 1 (μ h n i t) x • x) volume ∧
      center (density (Scales.d q L n) 1 (μ h n i t))=(Scales.d q L n)⁻¹ • center (μ h n i t)) ∧
    ∀pDonor:Fin 2→Fin n→FullChartSmooth.Parameters,
      (∀h j,(pDonor h j).1∈smallSaddleBox)→(∀h j,‖(pDonor h j).2.2‖≤1/16)→
      (∀h (j:Fin n),CenteredChart.axesCLM
        (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
          FullChartSmooth.inverseTuple (pDonor h j))→
      let b:=fun h j i=>center (μ h j i t)
      let Cc:=fun j:Fin n=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
      let D:=fun (j:Fin n) i=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
        (coefficients (weight (κ/4) 1)
          (G j i 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
           G j i 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
      let row:=fun j:Fin n=>max (Real.toNNReal (Cc j))
        (max (Real.toNNReal ‖pDonor 1 j-pDonor 0 j‖)
          ((Finset.univ:Finset (Fin 4)).sup (fun i=>Real.toNNReal (D j i))))
      let Ecoord:ℝ:=((Finset.univ:Finset (Fin n)).sup row:NNReal)
      let d:=Scales.d q L n
      let τ:=Scales.tau q L n
      let A:=τ*Scales.h L^Scales.beta q
      let c:=fun h j=>HierarchyAlignedPositions.center b h j
      let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n ε (μ h) t
      let F:=fun h z=>(τ/d) • (U h (c h n+d • z)-U h (c h n))
      ∀pObs:Fin 2→FullChartSmooth.Parameters,
        (∀h,(pObs h).1∈smallSaddleBox)→(∀h,‖(pObs h).2.2‖≤1/16)→
        (∀h,CenteredChart.axesCLM (fun i=>center (density d 1 (μ h n i t)))=
          FullChartSmooth.inverseTuple (pObs h))→
        |SourcePhaseProjection.projected (pObs 1) (F 1)-SourcePhaseProjection.projected (pObs 0) (F 0)|≤
          Cphase*(32*A*‖pObs 1-pObs 0‖+135168*A*(5+4*Cy)*Ecoord) ∧
        |SourcePhaseProjection.projected (pObs 1) (F 1)-SourcePhaseProjection.projected (pObs 0) (F 0)|≤
          Ccompare*A*(‖pObs 1-pObs 0‖+Ecoord)

theorem exists_constants {cGap σObs κ : ℝ} (hc : 0<cGap) (hc1 : cGap≤1)
    (hObs : 0<σObs) (hκ : 0<κ) (hκmax : κ≤1/4) :
    ∃Cy:ℝ,1≤Cy ∧ ∃Cphase:ℝ,0<Cphase ∧
    let Ccompare:=comparisonConstant Cy Cphase
    0<Ccompare ∧ ∃Cproj:ℝ,0<Cproj ∧ ∃Cp:ℝ,0<Cp ∧ ∃Cchart:ℝ,1≤Cchart ∧ ∃Cpatch:ℝ,1≤Cpatch ∧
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
        (((∀(j:Fin n)(l:Fin 4),DonorData (q:=q) (L:=L) (T:=T) (κ:=κ) (Λ:=Λ) (J:=J) (R:=R)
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
        LowerPhaseProjectionData q L T κ Λ τStar Cphase ε μ n G ∧
        ∀j:Fin n,PhasePatchData q L T κ Λ R M C σObs τStar Cpatch N ε μ j (G j)) ∧
        CoordinateComparisonData q L T κ Λ τStar Cy μ n G) ∧
        LowerCoordinatePhaseData q L T κ Λ τStar Cy Cphase Ccompare ε μ n G  :=by
  obtain ⟨Cy,hCy,Cphase,hCphase,Cproj,hCproj,Cp,hCp,Cchart,hCchart,Cpatch,hCpatch,hChoose⟩:=
    HierarchyMatchedLowerCoordinateComparisonC1.exists_constants hc hc1 hObs hκ hκmax
  have hCy0:0≤Cy:=(by norm_num:(0:ℝ)≤1).trans hCy
  have hK0:0≤5+4*Cy:=add_nonneg (by norm_num) (mul_nonneg (by norm_num) hCy0)
  have hCompare:0<comparisonConstant Cy Cphase:=
    mul_pos hCphase (add_pos_of_pos_of_nonneg (by norm_num)
      (mul_nonneg (by norm_num) hK0))
  refine ⟨Cy,hCy,Cphase,hCphase,hCompare,Cproj,hCproj,Cp,hCp,Cchart,hCchart,Cpatch,hCpatch,?_⟩
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,hSelect⟩:=hChoose
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 Xf Yf hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hGiven⟩:=hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hGiven,?_⟩
  have hCentered:=hGiven.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPhase:=hGiven.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [LowerCoordinatePhaseData]
  intro t ht hNative
  have hCoords:=hGiven.2 t ht hNative
  have hObserver:=hCentered t ht hNative
  refine ⟨hCoords.1,hObserver.1,?_⟩
  intro pDonor hpDonor hξDonor hActualDonor
  have hCmp:=hCoords.2 pDonor hpDonor hξDonor hActualDonor
  let b:=fun h j i=>center (μ h j i t)
  let Y:=fun h (j:Fin n)=>HierarchyAlignedPositions.normalizedPosition q L b h j
  let Cc:=fun j:Fin n=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
  let D:=fun (j:Fin n) i=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j i 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j i 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let e:=fun j:Fin n=>Cc j+Scales.positionRatio q L j*(∑i:Fin 4,‖Y 0 j i-Y 1 j i‖)+
    (Scales.a q L j/Scales.R L j)^2*(∑i:Fin 4,D j i)
  let Eweighted:ℝ:=((Finset.univ:Finset (Fin n)).sup (fun j=>Real.toNNReal (e j)):NNReal)
  let row:=fun j:Fin n=>max (Real.toNNReal (Cc j))
    (max (Real.toNNReal ‖pDonor 1 j-pDonor 0 j‖)
      ((Finset.univ:Finset (Fin 4)).sup (fun i=>Real.toNNReal (D j i))))
  let Ecoord:ℝ:=((Finset.univ:Finset (Fin n)).sup row:NNReal)
  have hMax:Eweighted≤(5+4*Cy)*Ecoord:=
    hCmp.2.2.2.2.2.2.2.1.trans hCmp.2.2.2.2.2.2.1
  have hE0:0≤Ecoord:=hCmp.2.2.2.2.2.2.2.2.1
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let A:=τ*Scales.h L^Scales.beta q
  let c:=fun h j=>HierarchyAlignedPositions.center b h j
  let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n ε (μ h) t
  let F:=fun h z=>(τ/d) • (U h (c h n+d • z)-U h (c h n))
  have hA0:0≤A:=mul_nonneg (Scales.tau_pos q L n).le
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  intro pObs hpObs hξObs hActualObs
  have hRaw:|SourcePhaseProjection.projected (pObs 1) (F 1)-SourcePhaseProjection.projected (pObs 0) (F 0)|≤
      Cphase*(32*A*‖pObs 1-pObs 0‖+135168*A*Eweighted):=by
    simpa only [A,τ,mul_assoc] using (hPhase t ht hNative pObs hpObs hξObs hActualObs).2
  have hSharp:|SourcePhaseProjection.projected (pObs 1) (F 1)-SourcePhaseProjection.projected (pObs 0) (F 0)|≤
      Cphase*(32*A*‖pObs 1-pObs 0‖+135168*A*(5+4*Cy)*Ecoord):=by
    have hh:=hRaw.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hMax (mul_nonneg (by norm_num:(0:ℝ)≤135168) hA0))) hCphase.le)
    simpa only [mul_assoc] using hh
  refine ⟨hSharp,?_⟩
  have hCoeff0:0≤135168*(5+4*Cy):=mul_nonneg (by norm_num) hK0
  have hFirst:32*A≤(32+135168*(5+4*Cy))*A:=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCoeff0) hA0
  have hSecond:135168*A*(5+4*Cy)≤(32+135168*(5+4*Cy))*A:=by
    rw [mul_right_comm (135168:ℝ) A (5+4*Cy)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num:(0:ℝ)≤32)) hA0
  have hh:=mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hFirst (norm_nonneg (pObs 1-pObs 0)))
    (mul_le_mul_of_nonneg_right hSecond hE0)) hCphase.le
  apply hSharp.trans
  simpa only [A,τ,←mul_add,←mul_assoc,comparisonConstant] using hh

end EulerLean.Patch.HierarchyMatchedLowerCoordinatePhaseC1
