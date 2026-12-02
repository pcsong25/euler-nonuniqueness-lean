import EulerLean.Patch.HierarchyMatchedLowerPhaseProjectionC1

/-! Actual SAME-G phase-slot patch differences for all real lifted phases.
The quiet absolute remainder is paid ONLY by the true full parameter
separation; both proportional L96/L384 rows retain all THREE companions. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerPhasePatchC1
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

private theorem global_phase_action (p:Fin 2→FullChartSmooth.Parameters)
    (E:Fin 2→Configuration) (A B Ca Cchart Cpatch:ℝ)
    (hCa:0≤Ca) (hChart:Cchart≤Cpatch) (hC1:Ca≤Cpatch) (hC2:Ca*(8/Real.pi)≤Cpatch)
    (hDiff:‖E 1-E 0‖≤A) (hQuiet:‖E 0‖≤B)
    (hAbs:∀h,|SourcePhaseProjection.angular (FullChartSmooth.inverseTuple (p h))
      (CenteredChart.axesCLM (E h))|≤Ca*‖E h‖)
    (hNear:∀θ0:ℝ,(∀h,|(p h).2.1-θ0|≤Real.pi/8)→
      |SourcePhaseProjection.angular (FullChartSmooth.inverseTuple (p 1)) (CenteredChart.axesCLM (E 1))-
        SourcePhaseProjection.angular (FullChartSmooth.inverseTuple (p 0)) (CenteredChart.axesCLM (E 0))|≤
        Cchart*(A+B*‖p 1-p 0‖)):
    |SourcePhaseProjection.angular (FullChartSmooth.inverseTuple (p 1)) (CenteredChart.axesCLM (E 1))-
      SourcePhaseProjection.angular (FullChartSmooth.inverseTuple (p 0)) (CenteredChart.axesCLM (E 0))|≤
      Cpatch*(A+B*‖p 1-p 0‖):=by
  have hA:0≤A:=(norm_nonneg _).trans hDiff
  have hB:0≤B:=(norm_nonneg _).trans hQuiet
  by_cases hClose:|(p 1).2.1-(p 0).2.1|≤Real.pi/4
  · let θ0:=((p 1).2.1+(p 0).2.1)/2
    have hθ1:|(p 1).2.1-θ0|≤Real.pi/8:=by
      rw [show (p 1).2.1-θ0=((p 1).2.1-(p 0).2.1)/2 from by dsimp only [θ0];ring,
        abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)]
      linarith only [hClose]
    have hθ0:|(p 0).2.1-θ0|≤Real.pi/8:=by
      rw [show (p 0).2.1-θ0= -(((p 1).2.1-(p 0).2.1)/2) from by dsimp only [θ0];ring,
        abs_neg,abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)]
      linarith only [hClose]
    have hAll:∀h:Fin 2,|(p h).2.1-θ0|≤Real.pi/8:=by
      intro h
      fin_cases h
      · exact hθ0
      · exact hθ1
    exact (hNear θ0 hAll).trans (mul_le_mul_of_nonneg_right hChart
      (add_nonneg hA (mul_nonneg hB (norm_nonneg _))))
  · have hFar:Real.pi/4 < |(p 1).2.1-(p 0).2.1|:=lt_of_not_ge hClose
    have hPhase:|(p 1).2.1-(p 0).2.1|≤‖p 1-p 0‖:=
      (norm_fst_le (p 1-p 0).2).trans (norm_snd_le (p 1-p 0))
    have hFactor:2≤(8/Real.pi)*‖p 1-p 0‖:=by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ Real.pi_pos).mpr
      linarith only [hFar,hPhase]
    have hSum:‖E 1‖+‖E 0‖≤A+2*B:=by
      have hh:‖E 1‖≤A+B:=(norm_le_norm_sub_add (E 1) (E 0)).trans (add_le_add hDiff hQuiet)
      linarith only [hh,hQuiet]
    have hPay:2*B≤(8/Real.pi)*(B*‖p 1-p 0‖):=
      (mul_le_mul_of_nonneg_right hFactor hB).trans_eq (by ac_rfl)
    calc
      _≤Ca*‖E 1‖+Ca*‖E 0‖:=(abs_sub _ _).trans (add_le_add (hAbs 1) (hAbs 0))
      _=Ca*(‖E 1‖+‖E 0‖):=(mul_add _ _ _).symm
      _≤Ca*(A+2*B):=mul_le_mul_of_nonneg_left hSum hCa
      _=Ca*A+Ca*(2*B):=mul_add _ _ _
      _≤Ca*A+Ca*((8/Real.pi)*(B*‖p 1-p 0‖)):=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hPay hCa)
      _=Ca*A+(Ca*(8/Real.pi))*(B*‖p 1-p 0‖):=by rw [mul_assoc]
      _≤Cpatch*A+Cpatch*(B*‖p 1-p 0‖):=add_le_add
        (mul_le_mul_of_nonneg_right hC1 hA)
        (mul_le_mul_of_nonneg_right hC2 (mul_nonneg hB (norm_nonneg _)))
      _=Cpatch*(A+B*‖p 1-p 0‖):=(mul_add _ _ _).symm

/-- Transparent OUTPUT: no common phase anchor or window. -/
def PhasePatchData (q L T κ Λ R M C σObs τStar:ℝ) (Cpatch:ℝ) (N:Fin 2→ℕ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (j:ℕ)
    (G:Fin 4→Fin 2→ℝ→Space ℤ):Prop :=
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let η:=Scales.eta q L j
  let a:=Scales.a q L j
  let ell:=σObs*d/2
  let b:=fun h i t=>center (μ h j i t)
  let Γ:=fun l=>Scales.Gamma q L j*ε l
  let Vp:=fun h i t=>HierarchyVelocitySplitting.nonself q L (N h) j i ε (fun j l=>μ h j l t)
  let remote:=fun h t=>HierarchyExteriorFiniteGradient.field q L (N h) j ε (fun j l=>μ h j l t)
  let point:=fun h i t=>∑l∈Finset.univ.erase i,(Γ l) • kernel (b h i t-b h l t)
  let r:=fun h i t=>(∫x:Plane,μ h j i t x • Vp h i t x)-
    (remote h t (b h i t)+point h i t)
  let A:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i) (b 0 i) (b 1 i)
  let D:=fun l t=>wienerNorm (κ/2-Λ*(t/τ)) 1
    (coefficients (weight (κ/4) 1) (G l 0 ((t/τ)/η^2)-G l 1 ((t/τ)/η^2)))
  let B:=fun i t=>C*η^2*((d/τ)*M*D i t+d*η^2*A i t)
  let position:=fun i l t=>‖(b 0 i t-b 0 l t)-(b 1 i t-b 1 l t)‖
  let Cabs:=4*HierarchyCentroidAverage.hessianConstant σObs+256/σObs^3
  let L96:=fun i t=>B i t+∑l∈Finset.univ.erase i,|Γ l| *
    ((4224*a^2/ell^3)*D l t+(96/ell^4)*variance (μ 1 j l t)*position i l t)
  let L384:=fun i t=>B i t+∑l∈Finset.univ.erase i,|Γ l| *
    ((4224*a^2/ell^3)*D l t+(384*a^2/ell^4)*position i l t)
  ∀t∈Icc (0:ℝ) T,t/τ≤τStar→
    (∀h i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h j i t) x • x) volume ∧
      center (density d 1 (μ h j i t))=d⁻¹ • b h i t) ∧
    ∀p:Fin 2→Parameters,
    (∀h,(p h).1∈smallSaddleBox)→(∀h,‖(p h).2.2‖≤1/16)→
    (∀h,CenteredChart.axesCLM (fun i=>center (density d 1 (μ h j i t)))=inverseTuple (p h))→
    ∀τObs:ℝ,0<τObs→
      let E:=fun h:Fin 2=>fun i:Fin 4=>(τObs/d) • r h i t
      let P:=fun h=>SourcePhaseProjection.angular (inverseTuple (p h)) (CenteredChart.axesCLM (E h))
      |P 1-P 0|≤Cpatch*((τObs/d)*(∑i:Fin 4,L96 i t)+Cabs*(τObs/τ)*η^2*‖p 1-p 0‖) ∧
      |P 1-P 0|≤Cpatch*((τObs/d)*(∑i:Fin 4,L384 i t)+Cabs*(τObs/τ)*η^2*‖p 1-p 0‖)

theorem exists_constants {cGap σObs κ : ℝ} (hc : 0<cGap) (hc1 : cGap≤1)
    (hObs : 0<σObs) (hκ : 0<κ) (hκmax : κ≤1/4) :
    ∃Cphase:ℝ,0<Cphase ∧ ∃Cproj:ℝ,0<Cproj ∧ ∃Cp:ℝ,0<Cp ∧ ∃Cchart:ℝ,1≤Cchart ∧ ∃Cpatch:ℝ,1≤Cpatch ∧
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
        LowerPhaseProjectionData q L T κ Λ τStar Cphase ε μ n G ∧
        ∀j:Fin n,PhasePatchData q L T κ Λ R M C σObs τStar Cpatch N ε μ j (G j) :=by
  obtain ⟨Cf,hCf,hForward⟩:=ForwardChart.source_box_forward_derivative_bound
  obtain ⟨Cphase,hCphase,Cproj,hCproj,Cp,hCp,Cchart,hCchart,hChoose⟩:=
    HierarchyMatchedLowerPhaseProjectionC1.exists_constants hc hc1 hObs hκ hκmax
  let Ca:=Cf*‖CenteredChart.axesCLM‖
  let Cpatch:=max Cchart (Ca*(1+8/Real.pi))+1
  have hCa:0≤Ca:=mul_nonneg hCf.le (norm_nonneg _)
  have hChartC:Cchart≤Cpatch:=(le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hFarC:Ca*(1+8/Real.pi)≤Cpatch:=(le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hC1:Ca≤Cpatch:=(le_mul_of_one_le_right hCa
    (le_add_of_nonneg_right (div_nonneg (by norm_num) Real.pi_pos.le))).trans hFarC
  have hC2:Ca*(8/Real.pi)≤Cpatch:=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hCa).trans hFarC
  refine ⟨Cphase,hCphase,Cproj,hCproj,Cp,hCp,Cchart,hCchart,Cpatch,hCchart.trans hChartC,?_⟩
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,hSelect⟩:=hChoose
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,
      hBall,hShape,hShapeSum,hMeanRemainder,hReduced,hGroup,hWeights,hFull,hTail,hCentered,hGraph,hMax,
      hPosition,hAligned,hLowerPhase⟩:=
    hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
      hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
      hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,
    hBall,hShape,hShapeSum,hMeanRemainder,hReduced,hGroup,hWeights,hFull,hTail,hCentered,hGraph,hMax,
    hPosition,hAligned,hLowerPhase,?_⟩
  intro j
  dsimp only [PhasePatchData]
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let η:=Scales.eta q L j
  let a:=Scales.a q L j
  let ell:=σObs*d/2
  let b:=fun h i t=>center (μ h j i t)
  let Γ:=fun l=>Scales.Gamma q L j*ε l
  let Vp:=fun h i t=>HierarchyVelocitySplitting.nonself q L (N h) j i ε (fun j l=>μ h j l t)
  let remote:=fun h t=>HierarchyExteriorFiniteGradient.field q L (N h) j ε (fun j l=>μ h j l t)
  let point:=fun h i t=>∑l∈Finset.univ.erase i,(Γ l) • kernel (b h i t-b h l t)
  let r:=fun h i t=>(∫x:Plane,μ h j i t x • Vp h i t x)-
    (remote h t (b h i t)+point h i t)
  let A:=fun i=>TranslatedGradientDifference.norm (d*(σObs/4)) (Vp 0 i) (Vp 1 i) (b 0 i) (b 1 i)
  let D:=fun l t=>wienerNorm (κ/2-Λ*(t/τ)) 1
    (coefficients (weight (κ/4) 1) (G j l 0 ((t/τ)/η^2)-G j l 1 ((t/τ)/η^2)))
  let M:=7*((512/cGap^2)+(33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2)*(16/cGap)
  let B:=fun i t=>C*η^2*((d/τ)*M*D i t+d*η^2*A i t)
  let position:=fun i l t=>‖(b 0 i t-b 0 l t)-(b 1 i t-b 1 l t)‖
  let Cabs:=4*HierarchyCentroidAverage.hessianConstant σObs+256/σObs^3
  let L96:=fun i t=>B i t+∑l∈Finset.univ.erase i,|Γ l| *
    ((4224*a^2/ell^3)*D l t+(96/ell^4)*variance (μ 1 j l t)*position i l t)
  let L384:=fun i t=>B i t+∑l∈Finset.univ.erase i,|Γ l| *
    ((4224*a^2/ell^3)*D l t+(384*a^2/ell^4)*position i l t)
  have hd:0<d:=Scales.d_pos q L j
  have hτ:0<τ:=Scales.tau_pos q L j
  intro t ht hClock
  have hMom (h:Fin 2) (i:Fin 4):Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h j i t) x • x) volume ∧
      center (density d 1 (μ h j i t))=d⁻¹ • b h i t:=by
    have hFirst:=(((hCentroid j i) t ht hClock).1 h).2.2.2.2.1
    exact ⟨hFirst,SpatialDensityMoments.first_moment hd hFirst⟩
  refine ⟨hMom,?_⟩
  intro p hp hξ hChart τObs hτObs
  have hChartP (h:Fin 2):CenteredChart.axesCLM (fun i=>d⁻¹ • b h i t)=inverseTuple (p h):=
    (congrArg CenteredChart.axesCLM (funext (fun i=>(hMom h i).2.2.symm))).trans (hChart h)
  have hRemainder (i:Fin 4):=(hRemainder j) t ht hClock i
  have hProjected:=(hProjected j) t ht hClock
  let E:=fun h:Fin 2=>fun i:Fin 4=>(τObs/d) • r h i t
  have hE0:‖E 0‖≤Cabs*(τObs/τ)*η^2:=by
    change ‖(τObs/d) • (fun i:Fin 4=>r 0 i t)‖≤_
    rw [norm_smul,Real.norm_of_nonneg (div_pos hτObs hd).le]
    apply (mul_le_mul_of_nonneg_left hProjected.1 (div_pos hτObs hd).le).trans_eq
    calc
      (τObs/d)*(Cabs*(d/τ)*η^2)=Cabs*((τObs/d)*(d/τ))*η^2:=by ac_rfl
      _=Cabs*(τObs/τ)*η^2:=by rw [div_mul_div_cancel₀ hd.ne']
  have hAbs (h:Fin 2):|SourcePhaseProjection.angular (inverseTuple (p h))
      (CenteredChart.axesCLM (E h))|≤Ca*‖E h‖:=by
    have hθ:|(p h).2.1-(p h).2.1|≤Real.pi/8:=by simp only [sub_self,abs_zero];positivity
    have hDom:inverseTuple (p h)∈ForwardChart.domain (p h).2.1:=
      LocalChart.physical_subset_forwardDomain _
        (LocalChart.inverseTuple_mem_physicalDomain _ _
          (LocalChart.source_box_mem_parameterDomain _ _ (hp h) hθ))
    rw [SourcePhaseProjection.angular_eq_phase_slot (p h).2.1 _ _ hDom]
    let J:AxesOffset→L[ℝ]Parameters:=fderiv ℝ (ForwardChart.forward (p h).2.1) (inverseTuple (p h))
    have hJ:‖J‖≤Cf:=by
      have hh:=hForward (p h).2.1 (p h) (hp h) hθ (hξ h)
      exact (le_add_of_nonneg_right (norm_nonneg
        (fderiv ℝ (fderiv ℝ (ForwardChart.forward (p h).2.1)) (inverseTuple (p h))))).trans hh
    have hSlot:|(J (CenteredChart.axesCLM (E h))).2.1|≤‖J (CenteredChart.axesCLM (E h))‖:=by
      change ‖(J (CenteredChart.axesCLM (E h))).2.1‖≤_
      exact (norm_fst_le (J (CenteredChart.axesCLM (E h))).2).trans (norm_snd_le _)
    exact hSlot.trans (((J.le_opNorm _).trans (mul_le_mul hJ
      (CenteredChart.axesCLM.le_opNorm _) (norm_nonneg _) hCf.le)).trans_eq (mul_assoc _ _ _).symm)
  have hDiff (F:Fin 4→ℝ) (hF:∀i,‖r 0 i t-r 1 i t‖≤F i):
      ‖E 1-E 0‖≤(τObs/d)*(∑i,F i):=by
    have hFn (i:Fin 4):0≤F i:=(norm_nonneg _).trans (hF i)
    have hRF:‖(fun i:Fin 4=>r 0 i t)-(fun i:Fin 4=>r 1 i t)‖≤∑i,F i:=by
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _=>hFn i)).mpr
      intro i
      exact (hF i).trans (Finset.single_le_sum (fun i _=>hFn i) (Finset.mem_univ i))
    rw [norm_sub_rev (E 1) (E 0)]
    change ‖(τObs/d) • (fun i:Fin 4=>r 0 i t)-(τObs/d) • (fun i:Fin 4=>r 1 i t)‖≤_
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (div_pos hτObs hd).le]
    exact mul_le_mul_of_nonneg_left hRF (div_pos hτObs hd).le
  have hBound (F:Fin 4→ℝ) (hF:∀i,‖r 0 i t-r 1 i t‖≤F i)
      (hNear:∀θ0:ℝ,(∀h,|(p h).2.1-θ0|≤Real.pi/8)→
        ‖(fderiv ℝ (ForwardChart.forward θ0) (inverseTuple (p 1))) (CenteredChart.axesCLM (E 1))-
          (fderiv ℝ (ForwardChart.forward θ0) (inverseTuple (p 0))) (CenteredChart.axesCLM (E 0))‖≤
          Cchart*((τObs/d)*(∑i,F i)+Cabs*(τObs/τ)*η^2*‖p 1-p 0‖)):
      |SourcePhaseProjection.angular (inverseTuple (p 1)) (CenteredChart.axesCLM (E 1))-
        SourcePhaseProjection.angular (inverseTuple (p 0)) (CenteredChart.axesCLM (E 0))|≤
        Cpatch*((τObs/d)*(∑i,F i)+Cabs*(τObs/τ)*η^2*‖p 1-p 0‖):=by
    apply global_phase_action p E _ _ Ca Cchart Cpatch hCa hChartC hC1 hC2 (hDiff F hF) hE0 hAbs
    intro θ0 hpθ
    have hDom (h:Fin 2):inverseTuple (p h)∈ForwardChart.domain θ0:=
      LocalChart.physical_subset_forwardDomain _
        (LocalChart.inverseTuple_mem_physicalDomain _ _
          (LocalChart.source_box_mem_parameterDomain _ _ (hp h) (hpθ h)))
    rw [SourcePhaseProjection.angular_eq_phase_slot θ0 _ _ (hDom 1),
      SourcePhaseProjection.angular_eq_phase_slot θ0 _ _ (hDom 0)]
    change ‖((_ - _):Parameters).2.1‖≤_
    exact ((norm_fst_le _).trans (norm_snd_le _)).trans (hNear θ0 hpθ)
  exact ⟨hBound (fun i=>L96 i t) (fun i=>(hRemainder i).2.1)
      (fun θ0 hpθ=>((hProjected.2 θ0 p hp hpθ hξ hChartP).1 τObs hτObs).1),
    hBound (fun i=>L384 i t) (fun i=>(hRemainder i).2.2.1)
      (fun θ0 hpθ=>((hProjected.2 θ0 p hp hpθ hξ hChartP).1 τObs hτObs).2)⟩

end EulerLean.Patch.HierarchyMatchedLowerPhasePatchC1
