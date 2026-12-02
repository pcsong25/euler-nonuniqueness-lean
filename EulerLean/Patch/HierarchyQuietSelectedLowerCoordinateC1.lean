import EulerLean.Patch.HierarchyQuietSelectedCurrentConcentrationC1
import EulerLean.Patch.SourceChartPhysicalPairGapC1
import EulerLean.Patch.HierarchyMatchedLowerCoordinatePhaseC1
import EulerLean.Scales.SourceEtaSmall
import EulerLean.Patch.SourcePhaseCoefficientPaths

/-! Scratch: one selected per-observer actual lower-coordinate/graph capability. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedLowerCoordinateC1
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


/-- OUTPUT only: the ENTIRE raw224 conclusion at ONE actual graph family. -/
def GraphComparisonData (cGap q L T κ Λ σObs R M C τStar J Cp Cchart Cpatch Cproj Cy Cphase Ccompare:ℝ)
    (hκ:0<κ) (N:Fin 2→ℕ) (ε:Fin 4→ℝ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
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
        LowerCoordinatePhaseData q L T κ Λ τStar Cy Cphase Ccompare ε μ n G

/-- OUTPUT only: ENTIRE239 inner packet at THIS explicitly chosen phase pair. -/
def GivenCoefficientPairData (q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt r CpatchQ : ℝ) (n N : ℕ)
    (Ω : Fin 2→ℝ→Plane→ℝ) (μ : Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin 2→ℝ→ℝ) : Prop :=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let s0:=tin/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components tin τ d (μ h n)
  let un:=fun h=>velocity tin τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h s j=>centers (ν h) j s
  let γ:=fun h s=>CenteredChart.axesCLM (y h s)
  (∀h,PhaseWitnessData q L δ tin S Cphase Cres n N (Ω h) (μ h) (Φ h)) ∧ (
    let Θ:=fun h s=>Φ h (time tin τ s)
    let ΔΘ:=fun s=>Θ 1 s-Θ 0 s
    AbsolutelyContinuousOnInterval ΔΘ (-s0) S ∧ ContinuousOn ΔΘ (Icc (-s0) S) ∧
    ContDiffOn ℝ 1 ΔΘ (Ioo (-s0) S) ∧ ΔΘ (-s0)=0 ∧
    ∀s∈Ioo (-s0) S,∀Z:Fin 2→Plane,∀r ell:ℝ,
      0 < r → 0 < ell → r ≤ ell/8 → 4*(d*r) < δ*Scales.R L n →
      (∀h,∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (Z h+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ h k j (time tin τ s) x=0)→
      (∀h j,centers (μ h n) j (time tin τ s)∈Metric.closedBall
        (Z h+(Scales.R L n:Plane)) (δ*Scales.R L n))→
      (∀h j,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers (ν h) j s) r→ν h j s x=0)→
      (∀h i j,j≠i→ell≤‖centers (ν h) i s-centers (ν h) j s‖)→
      let p:Fin 2→FullChartSmooth.Parameters:=fun h=>
        ((Intrinsic.A (γ h s).1.1 (γ h s).1.2,ActualSaddle.U (γ h s).1.1 (γ h s).1.2,
          ActualSaddle.V (γ h s).1.1 (γ h s).1.2),(Θ h s,(γ h s).2))
      let m:=fun h=>Vortex.centroid (y h s 0) (y h s 1) (y h s 2) (y h s 3)
      let Fℓ:=fun h=>HierarchyNormalizedRemoteSplit.centered tin τ d
        (HierarchyNormalizedRemoteSplit.lower q L n strength (μ h)) s (m h)
      let Fᵤ:=fun h=>HierarchyNormalizedRemoteSplit.centered tin τ d
        (HierarchyNormalizedRemoteSplit.upper q L N n strength (μ h)) s (m h)
      let Pℓ:=fun h=>SourcePhaseProjection.projected (p h) (Fℓ h)
      let Pᵤ:=fun h=>SourcePhaseProjection.projected (p h) (Fᵤ h)
      let e:=fun h j=>deriv (centroid (ν h j)) s-
        PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) s j
      let E:=fun h=>(1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r)
        (centers (ν h)) (Vn h) s)*(∑j,CorrectedEnergyStatic.variance (ν h j s))
      let ρ:=(SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0))+
        (Pℓ 1-Pℓ 0)+(Pᵤ 1-Pᵤ 0)+
        (HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0))
      let R:=SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1*((p 1).1.1-(p 0).1.1)+
        SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1*((p 1).1.2.1-(p 0).1.2.1)+
        SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1*((p 1).1.2.2-(p 0).1.2.2)+ρ
      (∀h,SourcePhaseProjection.projected (p h) (fun x=>Vn h s (m h+x))=Pℓ h+Pᵤ h) ∧
      |SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1|≤Clinear ∧
      |SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1|≤Clinear ∧
      |SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1|≤Clinear ∧
      HasDerivAt ΔΘ R s ∧ deriv ΔΘ s=R ∧
      |ρ|≤Cquad*((‖(p 1).2.2‖+‖(p 0).2.2‖)*‖(p 1).2.2-(p 0).2.2‖+
        ‖(p 0).2.2‖^2*‖SourceQuadraticOffsetDifference.shapeCoordinates (p 1)-
          SourceQuadraticOffsetDifference.shapeCoordinates (p 0)‖)+
        |Pℓ 1-Pℓ 0|+|Pᵤ 1-Pᵤ 0|+Cres*(E 1+E 0)) ∧
    ScaledQueryData q L tin S Cscaled Cevt n μ Φ ∧
    QuietAngularPatchData q L r tin S CpatchQ n (Ω 0) (μ 0) (Φ 0) ∧
    CoefficientPathsData q L tin S n μ


private theorem given_pair_exists {q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt r CpatchQ:ℝ}
    {n N:ℕ} {Ω:Fin 2→ℝ→Plane→ℝ} {μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ}
    (h:CoefficientRelativePhaseData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt r CpatchQ n N Ω μ):
    ∃Φ,GivenCoefficientPairData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt r CpatchQ n N Ω μ Φ:=h

/-- Two actual zero-anchored packets agree on their physical CLOSED overlap.
The derivative of their difference is literally zero; no endpoint jet is used. -/
private theorem phase_eq_on {q L δ tin₀ S₀ tin₁ S₁ Cphase Cres:ℝ} {n N:ℕ}
    {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ} {Φ Ψ:ℝ→ℝ}
    (hΦ:PhaseWitnessData q L δ tin₀ S₀ Cphase Cres n N Ω μ Φ)
    (hΨ:PhaseWitnessData q L δ tin₁ S₁ Cphase Cres n N Ω μ Ψ)
    {t:ℝ} (ht:0≤t) (htΦ:t≤tin₀+Scales.tau q L n*S₀)
    (htΨ:t≤tin₁+Scales.tau q L n*S₁):Φ t=Ψ t:=by
  have hCΦ:ContinuousOn Φ (Icc (0:ℝ) (tin₀+Scales.tau q L n*S₀)):=hΦ.2.2.2.2.1
  have hCΨ:ContinuousOn Ψ (Icc (0:ℝ) (tin₁+Scales.tau q L n*S₁)):=hΨ.2.2.2.2.1
  have hD (s:ℝ) (hs:s∈Ioo (0:ℝ) t):HasDerivAt (fun u=>Φ u-Ψ u) 0 s:=by
    have h₀:=hΦ.2.2.2.2.2.2.2.2.2.1 s ⟨hs.1,hs.2.trans_le htΦ⟩
    have h₁:=hΨ.2.2.2.2.2.2.2.2.2.1 s ⟨hs.1,hs.2.trans_le htΨ⟩
    simpa only [sub_self] using! h₀.sub h₁
  have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f:=fun u=>Φ u-Ψ u) (f':=fun _=>0) ht
    ((hCΦ.mono (Icc_subset_Icc le_rfl htΦ)).sub
      (hCΨ.mono (Icc_subset_Icc le_rfl htΨ))) hD intervalIntegrable_const
  have hΦ0:Φ 0=0:=hΦ.2.2.2.2.2.2.1
  have hΨ0:Ψ 0=0:=hΨ.2.2.2.2.2.2.1
  simp only [intervalIntegral.integral_zero,hΦ0,hΨ0,sub_self,sub_zero] at hFTC
  exact sub_eq_zero.mp hFTC.symm


/-- Actual axes coordinates with an explicitly retained real physical lift. -/
def actualParameters (q L:ℝ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (j:ℕ)
    (Φ:ℝ→ℝ) (t:ℝ):FullChartSmooth.Parameters:=
  let γ:=CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ j i t)))
  ((Intrinsic.A γ.1.1 γ.1.2,ActualSaddle.U γ.1.1 γ.1.2,ActualSaddle.V γ.1.1 γ.1.2),
    (Φ t,γ.2))

private theorem packet_parameters {q L δ T Cphase Cres:ℝ} {j N:ℕ}
    {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ} {Φ:ℝ→ℝ}
    (hΦ:PhaseWitnessData q L δ 0 (T/Scales.tau q L j) Cphase Cres j N Ω μ Φ)
    (hBox:∀t∈Icc (0:ℝ) T,CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L j) 1 (μ j i t)))∈SourceQuietChartClosure.sourceBox):
    ∀t∈Icc (0:ℝ) T,
      (∀i,Integrable (fun x:Plane=>μ j i t x • x) volume ∧
        Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ j i t) x • x) volume ∧
        center (density (Scales.d q L j) 1 (μ j i t))=(Scales.d q L j)⁻¹ • center (μ j i t)) ∧
      (actualParameters q L μ j Φ t).1∈smallSaddleBox ∧
      ‖(actualParameters q L μ j Φ t).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ j i t)))=
        FullChartSmooth.inverseTuple (actualParameters q L μ j Φ t):=by
  have hτ:0<Scales.tau q L j:=Scales.tau_pos q L j
  have hEnd:0+Scales.tau q L j*(T/Scales.tau q L j)=T:=by
    rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have hMom:=hΦ.1
  have hInv:=hΦ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro t ht
  have hc:=SourceQuietChartPaths.coordinates (hBox t ht)
  have hU:=hc.1
  have hV:=hc.2.1
  have hA:=hc.2.2.1
  have hUbound:=hc.2.2.2.1
  have hVbound:=hc.2.2.2.2.1
  have hξ:=hc.2.2.2.2.2.1
  have hs:t/Scales.tau q L j∈Icc (-(0/Scales.tau q L j)) (T/Scales.tau q L j):=by
    simpa only [zero_div,neg_zero,mem_Icc] using And.intro (div_nonneg ht.1 hτ.le)
      ((div_le_div_iff_of_pos_right hτ).mpr ht.2)
  have hTime:time 0 (Scales.tau q L j) (t/Scales.tau q L j)=t:=by
    rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  refine ⟨?_,?_,hξ,?_⟩
  · simpa only [hEnd,TransportMoment.centroid,CorrectedEnergyStatic.center] using hMom t (by rwa [hEnd])
  · change ((Intrinsic.A _ _,ActualSaddle.U _ _,ActualSaddle.V _ _)∈smallSaddleBox)
    rw [←hU,←hV]
    simp only [smallSaddleBox,mem_prod,mem_Icc]
    exact ⟨⟨by linarith only [(abs_le.mp hA).1],by linarith only [(abs_le.mp hA).2]⟩,
      ⟨by simpa only [neg_div] using (abs_le.mp hUbound).1,(abs_le.mp hUbound).2⟩,
      ⟨by simpa only [neg_div] using (abs_le.mp hVbound).1,(abs_le.mp hVbound).2⟩⟩
  · simpa only [ClusterCorrectedTransport.centers,SourceNormalizationExteriorC1.components,TransportMoment.centroid,
      CorrectedEnergyStatic.center,hTime,
      actualParameters] using hInv (t/Scales.tau q L j) hs



/-- Literal finite nonnegative manuscript maximum, including the empty index set. -/
def coordinateMaximum (q L κ Λ:ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ) (t:ℝ):ℝ:=
  let b:=fun h j i=>center (μ h j i t)
  let D:=fun (j:Fin n) i=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j i 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j i 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  ((Finset.univ:Finset (Fin n)).sup (fun j=>max
    (Real.toNNReal ‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖)
    (max (Real.toNNReal ‖actualParameters q L (μ 1) j (Φ j.castSucc 1) t-
      actualParameters q L (μ 0) j (Φ j.castSucc 0) t‖)
      ((Finset.univ:Finset (Fin 4)).sup (fun i=>Real.toNNReal (D j i))))):NNReal)

private theorem coordinateMaximum_zero {q L κ Λ:ℝ}
    {μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ} {n:ℕ}
    {Φ:Fin (n+1)→Fin 2→ℝ→ℝ} {G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ}
    (hCc:∀j:Fin n,HierarchyAlignedPositions.alignedCenterDifference L
      (fun h k i=>center (μ h k i 0)) n j=0)
    (hp:∀j:Fin n,actualParameters q L (μ 1) j (Φ j.castSucc 1) 0=
      actualParameters q L (μ 0) j (Φ j.castSucc 0) 0)
    (hD:∀(j:Fin n)(i:Fin 4),wienerNorm (κ/2) 1
      (coefficients (weight (κ/4) 1) (G j i 0 0-G j i 1 0))=0):
    coordinateMaximum q L κ Λ μ n Φ G 0=0:=by
  simp only [coordinateMaximum,zero_div,mul_zero,sub_zero,hCc,hp,sub_self,norm_zero,
    Real.toNNReal_zero,hD]
  simp only [←bot_eq_zero,Finset.sup_bot,max_self]
  rfl

/-- OUTPUT only: the original raw-history application of the ONE224 choice. -/
def RawGraphApplication (cGap σObs κ Λ R M C τStar J Cp Cchart Cpatch Cproj Cy Cphase Ccompare ηGraph:ℝ)
    (hκ:0<κ):Prop:=
      ∀{H:Fin 2→ℝ}{T q L δ:ℝ}{n:ℕ}{N:Fin 2→ℕ},
      0<T→(∀b,T≤H b)→3≤q→Real.log 8≤L→Real.log 2≤3*Scales.alpha q*L→
      0≤δ→δ≤1/64→Scales.h L/2≤δ→(∀b,n≤N b)→(∀j:Fin n,Scales.eta q L j<ηGraph)→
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
        GraphComparisonData cGap q L T κ Λ σObs R M C τStar J Cp Cchart Cpatch Cproj Cy Cphase Ccompare hκ N ε Ω μ n G

/-- OUTPUT only: the actual parameter substitution into every coordinate and phase row. -/
def ActualCoordinateData (q L T κ Λ τStar Cy Cphase Ccompare:ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  ∀t∈Icc (0:ℝ) T,(∀j:Fin n,t/Scales.tau q L j≤τStar)→
    (let p:=fun h (j:Fin n)=>actualParameters q L (μ h) j (Φ j.castSucc h) t;
      let b:=fun h j i=>center (μ h j i t)
      let Y:=fun h (j:Fin n)=>HierarchyAlignedPositions.normalizedPosition q L b h j
      let Cc:=fun j:Fin n=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
      let Dy:=fun (j:Fin n) i=>‖Y 0 j i-Y 1 j i‖
      let D:=fun (j:Fin n) i=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
        (coefficients (weight (κ/4) 1)
          (G j i 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
           G j i 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
      let e:=fun j:Fin n=>Cc j+Scales.positionRatio q L j*(∑i:Fin 4,Dy j i)+
        (Scales.a q L j/Scales.R L j)^2*(∑i:Fin 4,D j i)
      let X:=fun j:Fin n=>Cc j+(∑i:Fin 4,Dy j i)+(∑i:Fin 4,D j i)
      let row:=fun j:Fin n=>max (Real.toNNReal (Cc j))
        (max (Real.toNNReal ‖p 1 j-p 0 j‖)
          ((Finset.univ:Finset (Fin 4)).sup (fun i=>Real.toNNReal (D j i))))
      let Ecoord:ℝ:=((Finset.univ:Finset (Fin n)).sup row:NNReal)
      let Egraph:ℝ:=((Finset.univ:Finset (Fin n)).sup (fun j=>Real.toNNReal (X j)):NNReal)
      let Eweighted:ℝ:=((Finset.univ:Finset (Fin n)).sup (fun j=>Real.toNNReal (e j)):NNReal)
      (∀h j,Y h j=FullChartSmooth.inverseConfiguration (p h j)) ∧
      (∀j,‖Y 0 j-Y 1 j‖≤Cy*‖p 1 j-p 0 j‖) ∧
      (∀j i,Dy j i≤Cy*‖p 1 j-p 0 j‖) ∧
      (∀j,(∑i:Fin 4,Dy j i)≤4*Cy*‖p 1 j-p 0 j‖) ∧
      (∀j i,0≤D j i ∧ D j i≤Ecoord) ∧
      (∀j,Cc j≤Ecoord ∧ ‖p 1 j-p 0 j‖≤Ecoord) ∧
      Egraph≤(5+4*Cy)*Ecoord ∧ Eweighted≤Egraph ∧ 0≤Ecoord ∧ (n=0→Ecoord=0)) ∧ (
      let pDonor:=fun h (j:Fin n)=>actualParameters q L (μ h) j (Φ j.castSucc h) t;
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
      let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n strength (μ h) t
      let F:=fun h z=>(τ/d) • (U h (c h n+d • z)-U h (c h n))
      let pObs:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t;
      |SourcePhaseProjection.projected (pObs 1) (F 1)-SourcePhaseProjection.projected (pObs 0) (F 0)|≤
          Cphase*(32*A*‖pObs 1-pObs 0‖+135168*A*(5+4*Cy)*Ecoord) ∧
      |SourcePhaseProjection.projected (pObs 1) (F 1)-SourcePhaseProjection.projected (pObs 0) (F 0)|≤
          Ccompare*A*(‖pObs 1-pObs 0‖+Ecoord))

/-- Honest requested-prefix stops. All hard evolution and graph facts are OUTPUTS. -/
def SelectedLowerCoordinateCapability (q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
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
        coordinateMaximum q L (1/4) Λ μ n Φ G 0=0


private theorem actual_coordinates {q L T κ Λ τStar Cy Cphase Ccompare cGap σObs R M C J Cp Cchart Cpatch Cproj:ℝ}
    {hκ:0<κ} {n:ℕ} {N:Fin 2→ℕ}
    {Ω:Fin 2→ℝ→Plane→ℝ} {μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ}
    {Φ:Fin (n+1)→Fin 2→ℝ→ℝ} {G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ}
    (hG:GraphComparisonData cGap q L T κ Λ σObs R M C τStar J Cp Cchart Cpatch Cproj Cy Cphase Ccompare hκ N strength Ω μ n G)
    (hParam:∀t∈Icc (0:ℝ) T,∀h (j:Fin (n+1)),
      (actualParameters q L (μ h) j (Φ j h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) j (Φ j h) t).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
        FullChartSmooth.inverseTuple (actualParameters q L (μ h) j (Φ j h) t)):
    ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G:=by
  have hC:CoordinateComparisonData q L T κ Λ τStar Cy μ n G:=hG.1.2
  have hP:LowerCoordinatePhaseData q L T κ Λ τStar Cy Cphase Ccompare strength μ n G:=hG.2
  dsimp only [ActualCoordinateData]
  intro t ht hNative
  let pD:=fun h (j:Fin n)=>actualParameters q L (μ h) j (Φ j.castSucc h) t
  let pO:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  have hDon (h:Fin 2) (j:Fin n):
      (pD h j).1∈smallSaddleBox ∧ ‖(pD h j).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
        FullChartSmooth.inverseTuple (pD h j):=hParam t ht h j.castSucc
  have hObs (h:Fin 2):
      (pO h).1∈smallSaddleBox ∧ ‖(pO h).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
        FullChartSmooth.inverseTuple (pO h):=hParam t ht h (Fin.last n)
  refine ⟨?_,?_⟩
  · exact (hC t ht hNative).2 pD (fun h j=>(hDon h j).1)
      (fun h j=>(hDon h j).2.1) (fun h j=>(hDon h j).2.2)
  · exact (hP t ht hNative).2.2 pD (fun h j=>(hDon h j).1)
      (fun h j=>(hDon h j).2.1) (fun h j=>(hDon h j).2.2) pO
      (fun h=>(hObs h).1) (fun h=>(hObs h).2.1) (fun h=>(hObs h).2.2)

private theorem selected_bound {q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ ηGraph ηQuiet Cquiet ε:ℝ}
    {N:ℕ} {hq₁:1<q} (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (hη:∀j:ℕ,Scales.eta q L j<ηGraph)
    (hRaw:RawGraphApplication (ap/2) (1/2) (1/4) Λ (1/8)
      (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
      Cgraph τStar J Cp Cchart Cpatch Cproj Cy CphaseLower Ccompare ηGraph (by norm_num))
    (degrees:Finset ℕ) (hNumeric:QuietNumericalData q L B ε δ rn ηQuiet (2*Cquiet) degrees)
    {p:Parameters q L B N} {u:ℝ→VortexState}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hQuiet:QuietData q L B δ rn Cquiet N eQ p)
    (hTagT:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (hPaths:SelectedCoefficientPathsCapability q L B δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N p u eQ eT)
    (hInitial:InitialComparisonData q L B N p u eQ eT) (hτStar:0<τStar):
    SelectedLowerCoordinateCapability q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT:=by
  classical
  dsimp only [SelectedLowerCoordinateCapability]
  intro ψ n hn T hT hEnd
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let Ω0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyEulerParameterFamily.initial q L B p
    else TriggeredHierarchyInitialData.initial q L B p (u 0) ψ
  let X:=fun (h:Fin 2)=>if h=0 then (eQ p).flow else (eT ψ).flow
  let Y:=fun (h:Fin 2)=>if h=0 then (eQ p).inverseFlow else (eT ψ).inverseFlow
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.initialTag q L B p
    else TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let Z:=fun h=>TransportedCanonicalReference.reference 1 (Ω h)
  have hQP:=QuietHierarchyFiniteTagDataC1.properties hQuiet.2.1 hQuiet.2.2.2.2.2.2.2.2.1 p
  have hTP:=TriggeredHierarchyFiniteTagDataC1.properties p (u 0) hTagT ψ
  have hAll (h:Fin 2):
      Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h) ∧
      Flow.ExactTransportOn 1 (Ω h) (Ω0 h) (X h) ∧ MemLp (Ω0 h) 1 volume ∧ MemLp (Ω0 h) ⊤ volume ∧
      Ω0 h=HierarchyVelocitySplitting.density q L N strength (μ0 h) ∧
      (∀k:ℕ,∀i:Fin 4,Flow.ExactTransportOn 1 (μ h k i) (μ0 h k i) (X h)) ∧
      (∀k≤N,∀i:Fin 4,MemLp (μ0 h k i) 1 volume ∧ MemLp (μ0 h k i) ⊤ volume ∧
        (∀ᵐx∂(volume:Measure Plane),0≤μ0 h k i x) ∧ (∫x:Plane,μ0 h k i x)=1 ∧
        HasCompactSupport (μ0 h k i) ∧ AEStronglyMeasurable (Function.uncurry (μ h k i))
          (((volume:Measure ℝ).restrict (Icc 0 1)).prod (volume:Measure Plane))) ∧
      ∀k:ℕ,N<k→∀i:Fin 4,μ0 h k i=0 ∧ μ h k i=0:=by
    fin_cases h
    · exact hQP
    · exact hTP
  have hReg (h:Fin 2) (k:Fin (N+1)):=CanonicalQuietStopMonitorsC1.properties zero_lt_one
    (Scales.d_pos q L k) (hAll h).1 (hAll h).2.1 (hAll h).2.2.1 (hAll h).2.2.2.1
    (μ h k) (μ0 h k) ((hAll h).2.2.2.2.2.1 k)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.2) (Scales.R L k:Plane)
  have hQData:=hQuiet.2.2.2.2.2.2.2.2.2.2
  intro hMacroStop hBoxStop hCoreStop hHighGap hHighCore
  have hTime (t:ℝ) (ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hEnd⟩
  have hMacro (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z h t+(Scales.R L k:Plane))
        (δ*Scales.R L k)→μ h k i t x=0:=by
    let j:Fin (N+1):=⟨k,Nat.lt_succ_of_le hk⟩
    apply (((hReg h j).2.2.2.2.2.1 t (hTime t ht) _
      (mul_nonneg hδ.le (Scales.R_pos L k).le)).mp ?_) i
    fin_cases h
    · exact (hQData t (hTime t ht) j).2.2.1.le
    · exact hMacroStop t ht k hk
  have hTop (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (i:Fin 4):MemLp (μ h k i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hAll h).1
      ((hAll h).2.2.2.2.2.1 k i) ((hAll h).2.2.2.2.2.2.1 k hk i).2.1 t (hTime t ht)).1
  have hBox (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤n):
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L k) 1 (μ h k i t)))∈SourceQuietChartClosure.sourceBox:=by
    fin_cases h
    · exact interior_subset (hQData t (hTime t ht) ⟨k,Nat.lt_succ_of_le (hk.trans hn.le)⟩).1
    · exact hBoxStop t ht k hk
  have hEach (j:Fin ((n:ℕ)+1)):∃φ:Fin 2→ℝ→ℝ,
      GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j) Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ φ:=by
    let k:Fin (N+1):=⟨j,lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) (Nat.lt_succ_of_lt hn)⟩
    have hjN:(k:ℕ)<N:=(Nat.le_of_lt_succ j.isLt).trans_lt hn
    have hFinish:0+Scales.tau q L j*(T/Scales.tau q L j)=T:=by
      rw [zero_add,mul_div_cancel₀ _ (Scales.tau_pos q L j).ne']
    apply given_pair_exists
    have hh:=hPaths ψ k hjN 0 (T/Scales.tau q L j) le_rfl
      (div_nonneg hT.le (Scales.tau_pos q L j).le) (by rwa [hFinish]) (by rwa [hFinish])
    apply hh
    intro t ht
    exact hBox 1 t (by rwa [hFinish] at ht) j (Nat.le_of_lt_succ j.isLt)
  choose Φ hΦ using hEach
  have hParam (t:ℝ) (ht:t∈Icc (0:ℝ) T) (h:Fin 2) (j:Fin ((n:ℕ)+1)):=
    packet_parameters ((hΦ j).1 h) (fun t ht=>hBox h t ht j (Nat.le_of_lt_succ j.isLt)) t ht
  let σ:=fun (_:Fin 2) (_:ℝ) (k:ℕ)=>if k<n then (1/2:ℝ) else ap/2
  have hσ (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N):ap/2≤σ h t k:=by
    dsimp only [σ]
    split_ifs <;> linarith only [hapmax]
  have hσhi (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N):σ h t k≤1:=by
    dsimp only [σ]
    split_ifs <;> linarith only [hapmax]
  have hMatched (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:Fin (n:ℕ)):σ h t k=1/2:=if_pos k.isLt
  have hPhysicalCore (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N):
      ∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers (μ h k) i t)
        (σ h t k*Scales.d q L k/32)→μ h k i t x=0:=by
    let j:Fin (N+1):=⟨k,Nat.lt_succ_of_le hk⟩
    have hd:0<Scales.d q L k:=Scales.d_pos q L k
    have hRad:0≤σ h t k*Scales.d q L k/32:=by
      exact div_nonneg (mul_nonneg ((half_pos hap).le.trans (hσ h t ht k hk)) hd.le) (by norm_num)
    apply ((hReg h j).2.2.2.2.1 t (hTime t ht) _ hRad).mp
    have hPay:rn≤σ h t k/32:=by
      dsimp only [σ]
      split_ifs
      · nlinarith only [hrnmax,hapmax]
      · linarith only [hrnmax]
    have hLow:Scales.d q L k*rn≤σ h t k*Scales.d q L k/32:=by
      nlinarith only [mul_le_mul_of_nonneg_left hPay hd.le]
    fin_cases h
    · exact ((hQData t (hTime t ht) j).2.1.le.trans
        (mul_le_mul_of_nonneg_left (half_le_self hrn.le) hd.le)).trans hLow
    · by_cases hkn:k≤n
      · exact (hCoreStop t ht k hkn).trans hLow
      · have hnK:(n:ℕ)<k:=Nat.lt_of_not_ge hkn
        have hsig:σ 1 t k=ap/2:=if_neg (not_lt.mpr hnK.le)
        change _≤σ 1 t k*Scales.d q L k/32
        rw [hsig,show (ap/2)*Scales.d q L k/32=Scales.d q L k*(ap/64) by ring]
        exact hHighCore t ht k hk hnK
  have hsep (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (i l:Fin 4)
      (hl:l∈Finset.univ.erase i):σ h t k*Scales.d q L k≤‖centroid (μ h k i) t-centroid (μ h k l) t‖:=by
    have hd:0<Scales.d q L k:=Scales.d_pos q L k
    have hUse (h:Fin 2) (hBoxK:CenteredChart.axesCLM
        (fun a=>center (density (Scales.d q L k) 1 (μ h k a t)))∈SourceQuietChartClosure.sourceBox):
        Scales.d q L k/2≤‖center (μ h k i t)-center (μ h k l t)‖:=by
      obtain ⟨hU,hV,hA,hUb,hVb,hξ,θ,hChart⟩:=SourceQuietChartPaths.coordinates hBoxK
      have hCoreN (a:Fin 4):∀ᵐx∂(volume:Measure Plane),x∉Metric.ball
          (center (density (Scales.d q L k) 1 (μ h k a t))) (2*σ h t k/32)→
          density (Scales.d q L k) 1 (μ h k a t) x=0:=by
        have hC:=hPhysicalCore h t ht k hk a
        rw [show σ h t k*Scales.d q L k/32=Scales.d q L k*(σ h t k/32) by ring] at hC
        have hNorm:=(SourceCenteredCarrierScalingC1.properties hd (hTop h t ht k hk a)
          (hMacro h t ht k hk a)).2.2.2.mp hC
        filter_upwards [hNorm] with x hx hout
        exact hx (fun hin=>hout (Metric.closedBall_subset_ball (by
          have hp:=hσ h t ht k hk
          nlinarith only [hp,hap]) hin))
      have hGap:=SourceChartPhysicalPairGapC1.properties hd (fun a=>μ h k a t)
        (hTop h t ht k hk) (fun _=>Z h t+(Scales.R L k:Plane))
        (fun _=>δ*Scales.R L k) (hMacro h t ht k hk) hA hUb hVb hξ hChart hCoreN
      exact hGap.2.1 i l (Finset.ne_of_mem_erase hl).symm
    fin_cases h
    · have hh:=hUse 0 (interior_subset (hQData t (hTime t ht) ⟨k,Nat.lt_succ_of_le hk⟩).1)
      have hs:σ 0 t k≤1/2:=by dsimp only [σ];split_ifs <;> linarith only [hapmax]
      have hPay:σ 0 t k*Scales.d q L k≤Scales.d q L k/2:=by
        nlinarith only [mul_le_mul_of_nonneg_right hs hd.le]
      exact hPay.trans hh
    · by_cases hkn:k≤n
      · have hh:=hUse 1 (hBox 1 t ht k hkn)
        have hs:σ 1 t k≤1/2:=by dsimp only [σ];split_ifs <;> linarith only [hapmax]
        have hPay:σ 1 t k*Scales.d q L k≤Scales.d q L k/2:=by
          nlinarith only [mul_le_mul_of_nonneg_right hs hd.le]
        exact hPay.trans hh
      · have hnK:(n:ℕ)<k:=Nat.lt_of_not_ge hkn
        simpa only [σ,if_neg (not_lt.mpr hnK.le),TransportMoment.centroid,CorrectedEnergyStatic.center]
          using! hHighGap t ht k hk hnK i l (Finset.ne_of_mem_erase hl)
  have hMargin:Scales.h L/2≤δ:=by
    have hm:=hNumeric.2.2.2.2.2.2.2.2.2.2.1 0
    have ha:0≤Scales.a q L 0:=(Scales.a_pos q L 0).le
    simp only [Scales.R,Scales.d,Nat.cast_zero,zero_pow (by norm_num:2≠0),mul_zero,Real.exp_zero,Real.one_rpow,mul_one] at hm ha
    nlinarith only [hm,ha,hδ]
  let b0:=fun (_:Fin 2) (j:Fin (n:ℕ)) i=>(Scales.R L j:Plane)+
    Scales.d q L j • CenteredGeometry.configuration 1 (p.val ⟨j,lt_trans j.isLt n.isLt⟩) 0 0 0 i
  have hDisk (h:Fin 2) (j:Fin (n:ℕ)) (i:Fin 4):μ0 h j i=ᵐ[volume]
      InitialClusterEnergy.translatedDensity (Scales.a q L j) (b0 h j i):=by
    apply Eventually.of_forall
    intro x
    fin_cases h
    · change QuietHierarchyInitialCarrier.initialTag q L B p j i x=_
      simp only [QuietHierarchyInitialCarrier.initialTag,dif_pos (j.isLt.le.trans hn.le),
        QuietHierarchyEulerParameterFamily.centers,b0,
        TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg]
    · change TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ j i x=_
      simp only [TriggeredHierarchyFiniteTagDataC1.initialTag,
        dif_pos (j.isLt.le.trans hn.le),TriggeredHierarchyInitialData.initialTag,TriggeredHierarchyInitialData.centers,
        if_neg (ne_of_lt (j.isLt.trans hn)),QuietHierarchyEulerParameterFamily.radii,
        QuietHierarchyEulerParameterFamily.centers,b0,TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,
        sub_eq_add_neg]
  obtain ⟨G,hG⟩:=hRaw hT (fun _=>hEnd) hq hNumeric.1 hNumeric.2.1 hδ.le hδmax hMargin
    (fun _=>hn.le) (fun j=>hη j) strength (fun i=>by fin_cases i <;> norm_num [ConfigurationField.strength])
    (fun h=>(hAll h).1) (fun h=>(hAll h).2.1) (fun h=>(hAll h).2.2.1) (fun h=>(hAll h).2.2.2.1)
    μ μ0 σ hσ hσhi hMatched (fun h k _ i=>(hAll h).2.2.2.2.2.1 k i)
    (fun h=>Eventually.of_forall fun x=>congrFun (hAll h).2.2.2.2.1 x)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).1)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.1)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.1)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.2.1)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.2.2.1)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.2.2.2)
    hsep hMacro hPhysicalCore b0 hDisk
  refine ⟨Φ,hΦ,?_,hParam,G,hG,actual_coordinates hG (fun t ht h j=>(hParam t ht h j).2),?_⟩
  · intro j tin S Ψ hΨ h t ht htT htΨ
    exact phase_eq_on ((hΦ j).1 h) (hΨ.1 h) ht
      (by simpa only [zero_add,mul_div_cancel₀ _ (Scales.tau_pos q L j).ne'] using htT) htΨ
  ·
    have hCc (j:Fin (n:ℕ)):HierarchyAlignedPositions.alignedCenterDifference L
        (fun h k i=>center (μ h k i 0)) n j=0:=
      (hInitial ψ).2.2.1 n hn.le j (j.isLt.le.trans hn.le)
    have hp (j:Fin (n:ℕ)):actualParameters q L (μ 1) j (Φ j.castSucc 1) 0=
        actualParameters q L (μ 0) j (Φ j.castSucc 0) 0:=by
      have hEqual (i:Fin 4):μ 1 j i 0=μ 0 j i 0:=
        ((hInitial ψ).2.2.2 ⟨j,lt_trans j.isLt n.isLt⟩ (j.isLt.trans hn)).1 i
      have hAxes:CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ 1 j i 0)))=
          CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ 0 j i 0))):=by
        congr 1
        funext i
        rw [hEqual i]
      have hPhi (h:Fin 2):Φ j.castSucc h 0=0:=(hΦ j.castSucc).1 h |>.2.2.2.2.2.2.1
      dsimp only [actualParameters]
      rw [hAxes,hPhi 1,hPhi 0]
    have hGC:GraphCouplingData q L T (1/4) Λ (1/2) τStar Cgraph (fun _=>N) strength μ n G:=
      hG.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hD (j:Fin (n:ℕ)) (i:Fin 4):wienerNorm ((1/4:ℝ)/2) 1
        (coefficients (weight ((1/4:ℝ)/4) 1) (G j i 0 0-G j i 1 0))=0:=by
      have hZero:0≤Scales.tau q L j*min (T/Scales.tau q L j) τStar:=
        mul_nonneg (Scales.tau_pos q L j).le (le_min (div_nonneg hT.le (Scales.tau_pos q L j).le) hτStar.le)
      have heq:=(hGC j i).2.2.1 0 ⟨le_rfl,hZero⟩
      have hi:=(hGC j i).2.1
      have hh:=heq.symm.trans hi
      simpa only [zero_div,mul_zero,sub_zero] using hh
    exact coordinateMaximum_zero hCc hp hD


theorem exists_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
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
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT :=by
  obtain ⟨Cy,hCy,CphaseLower,hCphaseLower,hCompare,Cproj,hCproj,Cp,hCp,Cchart,hCchart,Cpatch,hCpatch,
    ηGraph,hηGraph,τStar,hStar,Λ,hΛ,Cgraph,hCgraph,J,hJ,hTime,hApply⟩:=
    HierarchyMatchedLowerCoordinatePhaseC1.exists_constants (half_pos hap)
      (by linarith only [hapmax]) (by norm_num:(0:ℝ)<1/2) (by norm_num:(0:ℝ)<1/4) le_rfl
  have hRaw:RawGraphApplication (ap/2) (1/2) (1/4) Λ (1/8)
      (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
      Cgraph τStar J Cp Cchart Cpatch Cproj Cy CphaseLower
      (HierarchyMatchedLowerCoordinatePhaseC1.comparisonConstant Cy CphaseLower) ηGraph (by norm_num):=by
    intro H T q₀ L δ n N
    simpa only [show (1/2:ℝ)/4=1/8 by norm_num,GraphComparisonData] using
      @hApply H T q₀ L δ n N
  refine ⟨Cy,hCy,CphaseLower,hCphaseLower,hCompare,Cproj,hCproj,Cp,hCp,Cchart,hCchart,Cpatch,hCpatch,
    ηGraph,hηGraph,τStar,hStar,Λ,hΛ,Cgraph,hCgraph,J,hJ,hTime,?_⟩
  obtain ⟨Cupper,hCupper,Cupperproj,hCupperproj,Cscaled,hCscaled,Cquad,hCquad,Clinear,hClinear,
    Cres,hCres,Cphase,hCphase,sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,hPatchPos,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,hChooser⟩:=HierarchyQuietSelectedCurrentConcentrationC1.exists_constants
      hq hCfr hStar0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  refine ⟨Cupper,hCupper,Cupperproj,hCupperproj,Cscaled,hCscaled,Cquad,hCquad,Clinear,hClinear,
    Cres,hCres,Cphase,hCphase,sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,hPatchPos,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,Cr,hCr,Ccoef,hCcoef,?_⟩
  obtain ⟨Lη,hLη,hLη0,hAllEta⟩:=Scales.SourceEtaSmall.exists_threshold hq hηGraph.1 Ltop
  intro Lrequest
  obtain ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,hFamilies⟩:=
    hChooser (max Lη Lrequest)
  have hη:∀j:ℕ,Scales.eta q L j<ηGraph:=fun j=>(hAllEta L
    ((le_max_left _ _).trans ((le_max_right _ _).trans hL)) j).2.1
  refine ⟨L,max_le (le_max_left _ _ |>.trans hL)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hL)),
    hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,hη,?_⟩
  intro N
  obtain ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,
    hResidual,hRelative,hGrowth,hScaled,hNeutral,hUpper,hBudget,hPatch,hPaths,hCurrent⟩:=hFamilies N
  exact ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,
    hResidual,hRelative,hGrowth,hScaled,hNeutral,hUpper,hBudget,hPatch,hPaths,hCurrent,
    selected_bound hq hδ hδmax hrn hap hapmax hrnmax hη hRaw degrees hNumeric hQuiet hTop.2.1 hPaths hComparison hStar⟩

end EulerLean.Patch.HierarchyQuietSelectedLowerCoordinateC1
