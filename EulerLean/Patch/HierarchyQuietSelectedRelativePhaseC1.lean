import EulerLean.Patch.HierarchyQuietSelectedGlobalPhaseResidualC1
import EulerLean.Patch.HierarchyNormalizedRemotePhaseSplitC1
import EulerLean.Vortex.SourceQuadraticPhaseDifference

/-! Actual relative phase on the SAME selected original histories.
Both physical-zero lifts are chosen once before all native-time queries. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedRelativePhaseC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open QuietHierarchyEulerParameterFamily CorrectedEnergyStatic
open ReceiverShootingPhaseInterval (mStar psiMinus psiPlus cw CW)
open ReceiverCoefficient SignedCoefficient
open HierarchyQuietSelectedGlobalPhaseC1 HierarchyQuietSelectedGlobalPhaseResidualC1
open scoped ENNReal Topology

/-- OUTPUT only: the full original packet for an explicit SAME real lift. -/
def PhaseWitnessData (q L δ tin S C Cres : ℝ) (n N : ℕ)
    (Ω : ℝ→Plane→ℝ) (μ : ℕ→Fin 4→ℝ→Plane→ℝ) (Φ : ℝ→ℝ) : Prop :=
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let H := tin+τ*S
  let s0 := tin/τ
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un := velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn := ClusterVarianceDynamics.exteriorField strength ν un
  let y := fun s j=>centers ν j s
  let γ := fun s=>CenteredChart.axesCLM (y s)
  let ρ := fun t j=>CanonicalSpatialRescaling.density d 1 (μ n j t)
  let γp := fun t=>CenteredChart.axesCLM (fun j=>CorrectedEnergyStatic.center (ρ t j))
  (∀t∈Icc (0:ℝ) H,∀j,
    Integrable (fun x:Plane=>μ n j t x • x) volume ∧
    Integrable (fun x:Plane=>ρ t j x • x) volume ∧
    CorrectedEnergyStatic.center (ρ t j)=d⁻¹ • centroid (μ n j) t) ∧
  AbsolutelyContinuousOnInterval γp 0 H ∧ ContDiffOn ℝ 1 γp (Ioo 0 H) ∧
  AbsolutelyContinuousOnInterval Φ 0 H ∧ ContinuousOn Φ (Icc 0 H) ∧
    Φ 0=Complex.arg (γp 0).1.1-SourceCommonPhasePaths.relativePhase (γp 0).1/2 ∧
    Φ 0=0 ∧
    ContDiffOn ℝ 1 Φ (Ioo 0 H) ∧
    (∀t∈Icc (0:ℝ) H,
      (γp t).1.1=(‖(γp t).1.1‖:ℂ)*Reconstruction.phase (Φ t+SourceCommonPhasePaths.relativePhase (γp t).1/2) ∧
      (γp t).1.2=(‖(γp t).1.2‖:ℂ)*Reconstruction.phase (Φ t-SourceCommonPhasePaths.relativePhase (γp t).1/2)) ∧
    (∀t∈Ioo (0:ℝ) H,HasDerivAt Φ
      (((deriv (fun u=>(γp u).1.1) t/(γp t).1.1).im+
        (deriv (fun u=>(γp u).1.2) t/(γp t).1.2).im)/2) t) ∧
    let Θ:=fun s=>Φ (time tin τ s)
    AbsolutelyContinuousOnInterval Θ (-s0) S ∧ ContinuousOn Θ (Icc (-s0) S) ∧
    Θ (-s0)=Φ 0 ∧ ContDiffOn ℝ 1 Θ (Ioo (-s0) S) ∧
    (∀s∈Icc (-s0) S,
      (γ s).1.1=(‖(γ s).1.1‖:ℂ)*Reconstruction.phase (Θ s+SourceCommonPhasePaths.relativePhase (γ s).1/2) ∧
      (γ s).1.2=(‖(γ s).1.2‖:ℂ)*Reconstruction.phase (Θ s-SourceCommonPhasePaths.relativePhase (γ s).1/2)) ∧
    (∀s∈Icc (-s0) S,γ s=FullChartSmooth.inverseTuple
      ((Intrinsic.A (γ s).1.1 (γ s).1.2,ActualSaddle.U (γ s).1.1 (γ s).1.2,
        ActualSaddle.V (γ s).1.1 (γ s).1.2),(Θ s,(γ s).2))) ∧
    (∀s∈Ioo (-s0) S,HasDerivAt Θ
      (((deriv (fun u=>(γ u).1.1) s/(γ s).1.1).im+
        (deriv (fun u=>(γ u).1.2) s/(γ s).1.2).im)/2) s) ∧
    ∀s∈Ioo (-s0) S,∀Z:Plane,
      (∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j (time tin τ s) x=0)→
      (∀j,centers (μ n) j (time tin τ s)∈Metric.closedBall
        (Z+(Scales.R L n:Plane)) (δ*Scales.R L n))→
      ∀ r ell : ℝ, 0 < r → 0 < ell → r ≤ ell/8 → 4*(d*r) < δ*Scales.R L n →
      (∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers ν j s) r→ν j s x=0)→
      (∀i j,j≠i→ell≤‖centers ν i s-centers ν j s‖)→
      (|deriv Θ s-coordinatePhaseRate
        (Intrinsic.A (γ s).1.1 (γ s).1.2,ActualSaddle.U (γ s).1.1 (γ s).1.2,
          ActualSaddle.V (γ s).1.1 (γ s).1.2)|≤
        C*(‖(γ s).2‖^2+τ*Scales.h L^Scales.beta q+
          (1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
            (∑j,CorrectedEnergyStatic.variance (ν j s)))) ∧
      let p : FullChartSmooth.Parameters :=
        ((Intrinsic.A (γ s).1.1 (γ s).1.2,ActualSaddle.U (γ s).1.1 (γ s).1.2,
          ActualSaddle.V (γ s).1.1 (γ s).1.2),(Θ s,(γ s).2))
      let m:=Vortex.centroid (y s 0) (y s 1) (y s 2) (y s 3)
      let F:=fun x=>Vn s (m+x)
      let e:=fun j=>deriv (centroid (ν j)) s-
        PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s j
      let E:=(1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
        (∑ j,CorrectedEnergyStatic.variance (ν j s))
      (∀j,Integrable (fun x:Plane=>ν j s x*‖x-centers ν j s‖^2) volume) ∧
      (∀j,Integrable (fun x:Plane=>ν j s x • un s x) volume) ∧
      HasDerivAt y (fun j=>centroidRate (ν j) un s) s ∧
      HasDerivAt Θ (coordinatePhaseRate p.1+SourceQuadraticPhaseDifference.phaseError p+
        SourcePhaseProjection.projected p F+HierarchySourcePhaseResidualC1.patch p e) s ∧
      deriv Θ s-coordinatePhaseRate p.1=SourceQuadraticPhaseDifference.phaseError p+
        SourcePhaseProjection.projected p F+HierarchySourcePhaseResidualC1.patch p e ∧
      |SourceQuadraticPhaseDifference.phaseError p|≤Cres*‖p.2.2‖^2 ∧
      |HierarchySourcePhaseResidualC1.patch p e|≤Cres*E

/-- OUTPUT only: two fixed physical-zero lifts and their actual relative equation. -/
def RelativePhaseData (q L δ tin S Cphase Cres Cquad Clinear : ℝ) (n N : ℕ)
    (Ω : Fin 2→ℝ→Plane→ℝ) (μ : Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) : Prop :=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let s0:=tin/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components tin τ d (μ h n)
  let un:=fun h=>velocity tin τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h s j=>centers (ν h) j s
  let γ:=fun h s=>CenteredChart.axesCLM (y h s)
  ∃Φ:Fin 2→ℝ→ℝ,(∀h,PhaseWitnessData q L δ tin S Cphase Cres n N (Ω h) (μ h) (Φ h)) ∧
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
        |Pℓ 1-Pℓ 0|+|Pᵤ 1-Pᵤ 0|+Cres*(E 1+E 0)

private theorem expose_generic {A B C:Prop} {P:(ℝ→ℝ)→Prop}
    (h:A∧B∧C∧∃Φ,P Φ):∃Φ,A∧B∧C∧P Φ:=
  h.2.2.2.imp (fun _ hΦ=>⟨h.1,h.2.1,h.2.2.1,hΦ⟩)

private theorem expose_witness {q L δ tin S C Cres:ℝ} {n N:ℕ}
    {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ}
    (h:ZeroAnchoredGlobalPhaseResidualData q L δ tin S C Cres n N Ω μ):
    ∃Φ,PhaseWitnessData q L δ tin S C Cres n N Ω μ Φ:=by
  exact expose_generic h

private theorem rate_algebra (g1 g0 o1 o0 l1 l0 u1 u0 e1 e0:ℝ):
    (g1+o1+(l1+u1)+e1)-(g0+o0+(l0+u0)+e0)=
      (g1-g0)+((o1-o0)+(l1-l0)+(u1-u0)+(e1-e0)):=by ring

private theorem given_pair {q L δ tin S Cphase Cres Cquad Clinear:ℝ} {n N:ℕ}
    (hnN:n≤N) (_htin:0≤tin) (_hS:0≤S) (hEnd:tin+Scales.tau q L n*S≤1)
    (Ω:Fin 2→ℝ→Plane→ℝ) (Ω₀:Fin 2→Plane→ℝ) (X Y:Fin 2→ℝ→Plane→Plane)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h))
    (hΩtr:∀h,Flow.ExactTransportOn 1 (Ω h) (Ω₀ h) (X h))
    (htr:∀h,∀k≤N,∀j,Flow.ExactTransportOn 1 (μ h k j) (μ₀ h k j) (X h))
    (hInit:∀h,Ω₀ h=ᵐ[volume] HierarchyVelocitySplitting.density q L N strength (fun k j=>μ₀ h k j))
    (h1:∀h,∀k≤N,∀j,MemLp (μ₀ h k j) 1 volume)
    (hTop:∀h,∀k≤N,∀j,MemLp (μ₀ h k j) ⊤ volume)
    (hPackets:∀h,ZeroAnchoredGlobalPhaseResidualData q L δ tin S Cphase Cres n N (Ω h) (μ h))
    (hBox:∀h,∀t∈Icc (0:ℝ) (tin+Scales.tau q L n*S),CenteredChart.axesCLM
      (fun j=>center (density (Scales.d q L n) 1 (μ h n j t)))∈SourceQuietChartClosure.sourceBox)
    (hQuad:∀p₁ p₀:FullChartSmooth.Parameters,p₁.1∈smallSaddleBox→p₀.1∈smallSaddleBox→
      ‖p₁.2.2‖≤1/16→‖p₀.2.2‖≤1/16→
      |SourceQuadraticPhaseDifference.phaseError p₁-SourceQuadraticPhaseDifference.phaseError p₀|≤
        Cquad*((‖p₁.2.2‖+‖p₀.2.2‖)*‖p₁.2.2-p₀.2.2‖+
          ‖p₀.2.2‖^2*‖SourceQuadraticOffsetDifference.shapeCoordinates p₁-
            SourceQuadraticOffsetDifference.shapeCoordinates p₀‖))
    (hLinear:∀p₁∈smallSaddleBox,∀p₀∈smallSaddleBox,
      |SourcePhaseRateDifference.coefficientA p₁ p₀|+|SourcePhaseRateDifference.coefficientU p₁ p₀|+
        |SourcePhaseRateDifference.coefficientV p₁ p₀|≤Clinear):
    RelativePhaseData q L δ tin S Cphase Cres Cquad Clinear n N Ω μ:=by
  classical
  choose Φ hΦ using fun h:Fin 2=>expose_witness (hPackets h)
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let s0:=tin/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components tin τ d (μ h n)
  let un:=fun h=>velocity tin τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h s j=>centers (ν h) j s
  let γ:=fun h s=>CenteredChart.axesCLM (y h s)
  let Θ:=fun h s=>Φ h (time tin τ s)
  let ΔΘ:=fun s=>Θ 1 s-Θ 0 s
  have hAC (h:Fin 2):AbsolutelyContinuousOnInterval (Θ h) (-s0) S:=(hΦ h).2.2.2.2.2.2.2.2.2.2.1
  have hC (h:Fin 2):ContinuousOn (Θ h) (Icc (-s0) S):=(hΦ h).2.2.2.2.2.2.2.2.2.2.2.1
  have hD (h:Fin 2):ContDiffOn ℝ 1 (Θ h) (Ioo (-s0) S):=(hΦ h).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hStartPhi (h:Fin 2):Θ h (-s0)=Φ h 0:=(hΦ h).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPhiZero (h:Fin 2):Φ h 0=0:=(hΦ h).2.2.2.2.2.2.1
  dsimp only [RelativePhaseData]
  refine ⟨Φ,hΦ,(hAC 1).sub (hAC 0),(hC 1).sub (hC 0),(hD 1).sub (hD 0),?_,?_⟩
  · change Θ 1 (-s0)-Θ 0 (-s0)=0
    rw [hStartPhi,hStartPhi,hPhiZero,hPhiZero,sub_self]
  intro s hs Z r ell hr hell hrl hMargin hcarrier hCenters hsupp hsep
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
  have hQ (h:Fin 2):=(hΦ h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s hs (Z h) (hcarrier h) (hCenters h)
    r ell hr hell hrl hMargin (hsupp h) (hsep h)
  have hτ:0<τ:=Scales.tau_pos q L n
  have hStart:time tin τ (-s0)=0:=by
    dsimp only [time,s0]
    rw [mul_neg,mul_div_cancel₀ _ hτ.ne',add_neg_cancel]
  have ht:time tin τ s∈Icc (0:ℝ) 1:=by
    constructor
    · rw [←hStart]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.1.le hτ.le)
    · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2.le hτ.le)).trans hEnd
  have hSplit (h:Fin 2):SourcePhaseProjection.projected (p h) (fun x=>Vn h s (m h+x))=Pℓ h+Pᵤ h:=
    (HierarchyNormalizedRemotePhaseSplitC1.normalized_exterior_phase_split q L hnN strength
      (hflow h) (hΩtr h) (μ h) (fun k j=>μ₀ h k j) (htr h) (hInit h) (h1 h) (hTop h)
      tin s ht).2.2.2.2 (m h) (p h)
  have hSmall (h:Fin 2):(p h).1∈smallSaddleBox ∧ ‖(p h).2.2‖≤1/16:=by
    have hb:=hBox h (time tin τ s) ⟨ht.1,by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2.le hτ.le)⟩
    change γ h s∈SourceQuietChartClosure.sourceBox at hb
    obtain ⟨hUEq,hVEq,hA,hU,hV,hξ,_⟩:=SourceQuietChartPaths.coordinates hb
    rw [hUEq] at hU
    rw [hVEq] at hV
    refine ⟨?_,hξ⟩
    change (Intrinsic.A (γ h s).1.1 (γ h s).1.2,ActualSaddle.U (γ h s).1.1 (γ h s).1.2,
      ActualSaddle.V (γ h s).1.1 (γ h s).1.2)∈smallSaddleBox
    refine ⟨?_,?_,?_⟩ <;> constructor <;>
      linarith only [(abs_le.mp hA).1,(abs_le.mp hA).2,(abs_le.mp hU).1,
        (abs_le.mp hU).2,(abs_le.mp hV).1,(abs_le.mp hV).2]
  have hJet (h:Fin 2):HasDerivAt (Θ h)
      (coordinatePhaseRate (p h).1+SourceQuadraticPhaseDifference.phaseError (p h)+
        (Pℓ h+Pᵤ h)+HierarchySourcePhaseResidualC1.patch (p h) (e h)) s:=by
    have hh:HasDerivAt (Θ h)
      (coordinatePhaseRate (p h).1+SourceQuadraticPhaseDifference.phaseError (p h)+
        SourcePhaseProjection.projected (p h) (fun x=>Vn h s (m h+x))+
          HierarchySourcePhaseResidualC1.patch (p h) (e h)) s:=(hQ h).2.2.2.2.1
    rw [hSplit h] at hh
    exact hh
  have hColumns:=SourcePhaseRateDifference.column_difference (hSmall 1).1 (hSmall 0).1
  have hDelta:HasDerivAt ΔΘ R s:=by
    apply ((hJet 1).sub (hJet 0)).congr_deriv
    change (coordinatePhaseRate (p 1).1+SourceQuadraticPhaseDifference.phaseError (p 1)+
      (Pℓ 1+Pᵤ 1)+HierarchySourcePhaseResidualC1.patch (p 1) (e 1))-
      (coordinatePhaseRate (p 0).1+SourceQuadraticPhaseDifference.phaseError (p 0)+
      (Pℓ 0+Pᵤ 0)+HierarchySourcePhaseResidualC1.patch (p 0) (e 0))=R
    rw [rate_algebra,hColumns]
  have hColumnsBound:=hLinear (p 1).1 (hSmall 1).1 (p 0).1 (hSmall 0).1
  have hGA:|SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1|≤Clinear:=by
    linarith only [hColumnsBound,abs_nonneg (SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1),
      abs_nonneg (SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1)]
  have hGU:|SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1|≤Clinear:=by
    linarith only [hColumnsBound,abs_nonneg (SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1),
      abs_nonneg (SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1)]
  have hGV:|SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1|≤Clinear:=by
    linarith only [hColumnsBound,abs_nonneg (SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1),
      abs_nonneg (SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1)]
  refine ⟨hSplit,hGA,hGU,hGV,hDelta,hDelta.deriv,?_⟩
  have hOffset:=hQuad (p 1) (p 0) (hSmall 1).1 (hSmall 0).1 (hSmall 1).2 (hSmall 0).2
  have hPatch:|HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-
      HierarchySourcePhaseResidualC1.patch (p 0) (e 0)|≤Cres*(E 1+E 0):=
    ((abs_sub _ _).trans (add_le_add ((hQ 1).2.2.2.2.2.2.2) ((hQ 0).2.2.2.2.2.2.2))).trans_eq
      (mul_add Cres (E 1) (E 0)).symm
  calc
    |ρ|≤|SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0)|+
        |Pℓ 1-Pℓ 0|+|Pᵤ 1-Pᵤ 0|+
        |HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0)|:=
      (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _≤_:=add_le_add (add_le_add (add_le_add hOffset le_rfl) le_rfl) hPatch

/-- OUTPUT only: the SAME selected histories with a genuine relative phase. -/
def SelectedRelativePhaseCapability (q L B δ Cphase Cres Cquad Clinear:ℝ) (N:ℕ) (p:Parameters q L B N) (u:ℝ→VortexState)
    {hq₁:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)):Prop:=
  ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→∀tin S:ℝ,0≤tin→0≤S→
    0<tin+Scales.tau q L n*S→tin+Scales.tau q L n*S≤1→
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    (∀t∈Icc (0:ℝ) (tin+Scales.tau q L n*S),CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L n) 1 (μ 1 n i t)))∈SourceQuietChartClosure.sourceBox)→
    RelativePhaseData q L δ tin S Cphase Cres Cquad Clinear n N Ω μ

theorem exists_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃Cquad>0,∃Clinear≥1,∃Cres>0,∃Cphase>0,∃sEnt>0,
    let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    ∃ηQuiet>0,ηQuiet<1 ∧ ∃Cquiet≥1,
    HierarchyQuietConcentrationC1.TechnicalData rn Cpaper ηQuiet Cquiet ∧
    let Cvar:=2*Cquiet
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
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT :=by
  obtain ⟨Cquad,hCquad,hQuad⟩:=SourceQuadraticPhaseDifference.exists_bound
  obtain ⟨Clinear,hClinear,hLinear⟩:=SourcePhaseRateDifference.exists_bound
  obtain ⟨Cres,hCres,Cphase,hCphase,sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,hChooser⟩:=
    HierarchyQuietSelectedGlobalPhaseResidualC1.exists_constants hq hCfr hStar0 hc hcmax ε hε
      hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  refine ⟨Cquad,hCquad,Clinear,hClinear,Cres,hCres,Cphase,hCphase,sEnt,hEnt,
    ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,?_⟩
  intro Lrequest
  obtain ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,hFamilies⟩:=hChooser Lrequest
  refine ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,?_⟩
  intro N
  let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant (2*Cquiet)
  obtain ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,hResidual⟩:=hFamilies N
  refine ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,hResidual,?_⟩
  dsimp only [SelectedRelativePhaseCapability]
  intro ψ n hn tin S htin hS hPos hEnd hBoxT
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ pquiet).vorticity else (eT ψ).vorticity
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
    else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
  let Ω₀:=fun (h:Fin 2)=>if h=0 then QuietHierarchyEulerParameterFamily.initial q L Bquiet pquiet
    else TriggeredHierarchyInitialData.initial q L Bquiet pquiet (u 0) ψ
  let μ₀:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.initialTag q L Bquiet pquiet
    else TriggeredHierarchyFiniteTagDataC1.initialTag q L Bquiet pquiet (u 0) ψ
  let X:=fun (h:Fin 2)=>if h=0 then (eQ pquiet).flow else (eT ψ).flow
  let Y:=fun (h:Fin 2)=>if h=0 then (eQ pquiet).inverseFlow else (eT ψ).inverseFlow
  have hQuietParts:=hQuiet
  rcases hQuietParts with ⟨hCon,hQTag,hQPart,hQFactory,hQMom,hQC,hQU,hQinit,hPrefix,hQguard,hQGeometry⟩
  obtain ⟨hQflow,hQtrΩ,hQ1,hQTop,hQpartition,hQtr,hQprops,_⟩:=
    QuietHierarchyFiniteTagDataC1.properties hQTag hPrefix pquiet
  obtain ⟨hTflow,hTtrΩ,hT1,hTTop,hTpartition,hTtr,hTprops,_⟩:=
    TriggeredHierarchyFiniteTagDataC1.properties pquiet (u 0) hTop.2.1 ψ
  apply given_pair (Nat.le_of_lt_succ n.isLt) htin hS hEnd Ω Ω₀ X Y μ μ₀
  · intro h
    fin_cases h
    · exact hQflow
    · exact hTflow
  · intro h
    fin_cases h
    · exact hQtrΩ
    · exact hTtrΩ
  · intro h k hk j
    fin_cases h
    · exact hQtr k j
    · exact hTtr k j
  · intro h
    fin_cases h
    · exact Eventually.of_forall (fun x=>congrFun hQpartition x)
    · exact Eventually.of_forall (fun x=>congrFun hTpartition x)
  · intro h k hk j
    fin_cases h
    · exact (hQprops k hk j).1
    · exact (hTprops k hk j).1
  · intro h k hk j
    fin_cases h
    · exact (hQprops k hk j).2.1
    · exact (hTprops k hk j).2.1
  · exact hResidual ψ n hn tin S htin hS hPos hEnd hBoxT
  · intro h t ht
    fin_cases h
    · exact interior_subset (hQGeometry t ⟨ht.1,ht.2.trans hEnd⟩ n).1
    · exact hBoxT t ht
  · exact hQuad
  · exact fun p₁ hp₁ p₀ hp₀=>(hLinear p₁ hp₁ p₀ hp₀).2

end EulerLean.Patch.HierarchyQuietSelectedRelativePhaseC1
