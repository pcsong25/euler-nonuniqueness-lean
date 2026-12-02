import EulerLean.Patch.HierarchySourceGlobalPhaseC1
import EulerLean.Patch.HierarchySourcePhaseResidualC1
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Exact actual phase residual on the SAME physical-zero global lift.
The original native interval includes its full pre-entry age; all actual
normalization and derivative shifts precede the zero-start PDE query. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceGlobalPhaseResidualC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex ConfigurationField
open scoped ENNReal Topology

/-- Transparent OUTPUT retaining every old lift property and its actual residual. -/
def GlobalPhaseResidualData (q L δ tin S C Cres : ℝ) (n N : ℕ)
    (Ω : ℝ→Plane→ℝ) (μ : ℕ→Fin 4→ℝ→Plane→ℝ) : Prop :=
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
  ∃Φ:ℝ→ℝ,AbsolutelyContinuousOnInterval Φ 0 H ∧ ContinuousOn Φ (Icc 0 H) ∧
    Φ 0=Complex.arg (γp 0).1.1-SourceCommonPhasePaths.relativePhase (γp 0).1/2 ∧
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

theorem exists_bound : ∃ Cres : ℝ, 0 < Cres ∧ ∃ C : ℝ, 0 < C ∧
    ∀ {T q L δ S : ℝ} (_hT : 0 < T) (_hq : 3 ≤ q) (_hL : Real.log 8 ≤ L)
    (_hScale : Real.log 2 ≤ 3*Scales.alpha q*L) (_hδ : 0 < δ) (_hδmax : δ ≤ 1/64)
    {n N : ℕ} (_hnN : n ≤ N) (_hS : 0 ≤ S) {tin : ℝ} (_htin : 0 ≤ tin)
    (_hEnd : tin+Scales.tau q L n*S ≤ T)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (_hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (_hΩ1 : MemLp Ω₀ 1 volume) (_hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (_htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (_hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (_h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (_hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (_hpos : ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ k j x)
    (_hmass : ∀ k ≤ N, ∀ j, (∫ x : Plane, μ₀ k j x)=1)
    (_hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (_hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))),
    (
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
    let Vn := ClusterVarianceDynamics.exteriorField strength ν un
    let y := fun z j => centers ν j z
    (∀ s ∈ Ioo (0 : ℝ) S, ∀ Z : Plane,
      (∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j (time tin τ s) x=0) →
      (∀ j, centers (μ n) j (time tin τ s) ∈
        Metric.closedBall (Z+(Scales.R L n : Plane)) (δ*Scales.R L n)) →
      ∀ r ell : ℝ, 0 < r → 0 < ell → r ≤ ell/8 → 4*(d*r) < δ*Scales.R L n →
      (∀ j, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
      (∀ i j, j ≠ i → ell ≤ ‖centers ν i s-centers ν j s‖) →
      ∀ θ₀ : ℝ, ∀ p : FullChartSmooth.Parameters,
      p.1 ∈ smallSaddleBox → |p.2.1-θ₀| ≤ Real.pi/8 → ‖p.2.2‖ ≤ 1/16 →
      CenteredChart.axesCLM (y s)=FullChartSmooth.inverseTuple p →
      (∀ j, Integrable (fun x : Plane => ν j s x*‖x-centers ν j s‖^2) volume) ∧
      HasDerivAt y (fun j => centroidRate (ν j) un s) s ∧
      ∃ v : FullChartSmooth.Parameters,
        HasDerivAt (fun z => ForwardChart.forward θ₀ (CenteredChart.axesCLM (y z))) v s ∧
        ‖v-OffsetErrors.centralShapeVelocity (CenteredChart.axesCLM (y s))‖ ≤
          C*(‖p.2.2‖^2+τ*Scales.h L^Scales.beta q+
            (1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
              (∑ j, CorrectedEnergyStatic.variance (ν j s))) ∧
        HasDerivAt (fun z => ForwardChart.meanAngle θ₀
          (CenteredChart.axesCLM (y z)).1.1 (CenteredChart.axesCLM (y z)).1.2) v.2.1 s ∧
        |v.2.1-coordinatePhaseRate p.1| ≤
          C*(‖p.2.2‖^2+τ*Scales.h L^Scales.beta q+
            (1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
              (∑ j, CorrectedEnergyStatic.variance (ν j s)))) ∧
    (0<tin+τ*S→
      (∀t∈Icc (0:ℝ) (tin+τ*S),CenteredChart.axesCLM
        (fun j=>CorrectedEnergyStatic.center (CanonicalSpatialRescaling.density d 1 (μ n j t)))∈
          SourceQuietChartClosure.sourceBox)→
      HierarchySourceGlobalPhaseC1.GlobalPhaseData q L δ tin S C n N Ω μ)
    ) ∧
    (0<tin+Scales.tau q L n*S→
      (∀t∈Icc (0:ℝ) (tin+Scales.tau q L n*S),CenteredChart.axesCLM
        (fun j=>CorrectedEnergyStatic.center
          (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ n j t)))∈
          SourceQuietChartClosure.sourceBox)→
      GlobalPhaseResidualData q L δ tin S C Cres n N Ω μ) := by
  obtain ⟨Cres,hCres,hResidual⟩:=HierarchySourcePhaseResidualC1.exists_bound
  obtain ⟨C,hC,hGlobal⟩:=HierarchySourceGlobalPhaseC1.exists_bound
  refine ⟨Cres,hCres,C,hC,?_⟩
  intro T q L δ S hT hq hL hScale hδ hδmax n N hnN hS tin htin hEnd Ω Ω₀ X Y
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
  have hP:=hGlobal hT hq hL hScale hδ hδmax hnN hS htin hEnd hflow hΩtr hΩ1 hΩTop
    μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
  refine ⟨hP,?_⟩
  intro hH hBox
  have hData:=hP.2 hH hBox
  dsimp only [HierarchySourceGlobalPhaseC1.GlobalPhaseData] at hData
  dsimp only [GlobalPhaseResidualData]
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let H:=tin+τ*S
  let s0:=tin/τ
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let y:=fun s j=>centers ν j s
  let γ:=fun s=>CenteredChart.axesCLM (y s)
  let ρ:=fun t j=>CanonicalSpatialRescaling.density d 1 (μ n j t)
  let γp:=fun t=>CenteredChart.axesCLM (fun j=>CorrectedEnergyStatic.center (ρ t j))
  obtain ⟨hMom,hγAC,hγD,Φ,hΦAC,hΦC,hΦ0,hΦD,hPolar,hΦJet,
    hΘAC,hΘC,hΘ0,hΘD,hPolarN,hChart,hΘJet,hBound⟩:=hData
  let Θ:=fun s=>Φ (time tin τ s)
  have hτ : 0<τ:=Scales.tau_pos q L n
  have hStart : time tin τ (-s0)=0:=by
    dsimp only [time,s0]
    rw [mul_neg,mul_div_cancel₀ _ hτ.ne',add_neg_cancel]
  have hTime (s:ℝ) (hs:s∈Icc (-s0) S) : time tin τ s∈Icc (0:ℝ) H:=by
    constructor
    · rw [←hStart]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.1 hτ.le)
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)
  have hTimeO (s:ℝ) (hs:s∈Ioo (-s0) S) : time tin τ s∈Ioo (0:ℝ) H:=by
    constructor
    · rw [←hStart]
      exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hs.1 hτ)
    · exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hs.2 hτ)
  have hClock : ContDiff ℝ 1 (time tin τ):=by unfold time;fun_prop
  have hγDnative : ContDiffOn ℝ 1 γ (Ioo (-s0) S):=hγD.comp hClock.contDiffOn hTimeO
  refine ⟨hMom,hγAC,hγD,Φ,hΦAC,hΦC,hΦ0,hΦD,hPolar,hΦJet,
    hΘAC,hΘC,hΘ0,hΘD,hPolarN,hChart,hΘJet,?_⟩
  intro s hs Z hcarrier hCenters r ell hr hell hrl hMargin hsupp hsep
  refine ⟨hBound s hs Z hcarrier hCenters r ell hr hell hrl hMargin hsupp hsep,?_⟩
  let p : FullChartSmooth.Parameters:=
    ((Intrinsic.A (γ s).1.1 (γ s).1.2,ActualSaddle.U (γ s).1.1 (γ s).1.2,
      ActualSaddle.V (γ s).1.1 (γ s).1.2),(Θ s,(γ s).2))
  have hsC:=Ioo_subset_Icc_self hs
  obtain ⟨hUEq,hVEq,hA,hUU,hVV,hξ0,_⟩:=SourceQuietChartPaths.coordinates (hBox _ (hTime s hsC))
  rw [hUEq] at hUU
  rw [hVEq] at hVV
  change |Intrinsic.A (γ s).1.1 (γ s).1.2-1|≤1/16 at hA
  change |ActualSaddle.U (γ s).1.1 (γ s).1.2|≤1/16 at hUU
  change |ActualSaddle.V (γ s).1.1 (γ s).1.2|≤1/16 at hVV
  have hp : p.1∈smallSaddleBox:=by
    change (Intrinsic.A (γ s).1.1 (γ s).1.2,ActualSaddle.U (γ s).1.1 (γ s).1.2,
      ActualSaddle.V (γ s).1.1 (γ s).1.2)∈smallSaddleBox
    refine ⟨?_,?_,?_⟩ <;> constructor <;>
      linarith only [(abs_le.mp hA).1,(abs_le.mp hA).2,(abs_le.mp hUU).1,
        (abs_le.mp hUU).2,(abs_le.mp hVV).1,(abs_le.mp hVV).2]
  have hξ : ‖p.2.2‖≤1/16:=hξ0
  have hU : 0<s0+S:=by
    have he : τ*(s0+S)=H:=by dsimp only [s0,H];rw [mul_add,mul_div_cancel₀ _ hτ.ne']
    exact pos_of_mul_pos_right (he.symm ▸ hH) hτ.le
  let ν0:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let un0:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
  let V0:=ClusterVarianceDynamics.exteriorField strength ν0 un0
  let y0:=fun u j=>centers ν0 j u
  have hTimeShift (z:ℝ) : time 0 τ (z+s0)=time tin τ z:=by
    dsimp only [time,s0]
    rw [zero_add,mul_add,mul_div_cancel₀ _ hτ.ne',add_comm]
  have hνShift (z:ℝ) (j:Fin 4) : ν0 j (z+s0)=ν j z:=by
    change CanonicalSpatialRescaling.density d 1 (μ n j (time 0 τ (z+s0)))=_
    rw [hTimeShift]
    rfl
  have hyShift (z:ℝ) : y0 (z+s0)=y z:=by
    funext j
    change CorrectedEnergyStatic.center (ν0 j (z+s0))=_
    rw [hνShift]
    rfl
  have hγShift (z:ℝ) : CenteredChart.axesCLM (y0 (z+s0))=γ z:=congrArg _ (hyShift z)
  have hUnShift (z:ℝ) : un0 (z+s0)=un z:=by
    funext x
    simp only [un0,un,velocity,hTimeShift]
  have hCentroidShift (j:Fin 4) : (fun z=>centroid (ν0 j) (z+s0))=centroid (ν j):=by
    funext z
    change CorrectedEnergyStatic.center (ν0 j (z+s0))=_
    rw [hνShift]
    rfl
  have hDerivShift (j:Fin 4) : deriv (centroid (ν0 j)) (s+s0)=deriv (centroid (ν j)) s:=by
    rw [←deriv_comp_add_const,hCentroidShift]
  have hRateShift (j:Fin 4) : centroidRate (ν0 j) un0 (s+s0)=centroidRate (ν j) un s:=by
    simp only [centroidRate,hνShift,hUnShift]
  have hVAt (z:ℝ) : V0 (z+s0)=Vn z:=by
    funext x
    simp only [V0,Vn,ClusterVarianceDynamics.exteriorField,
      ClusterVarianceDynamics.clusterVorticity,hUnShift,hνShift]
  have heShift : (fun j=>deriv (centroid (ν0 j)) (s+s0)-
      PrescribedExteriorTransport.sourcePointVelocity strength (centers ν0) V0 (s+s0) j)=
      (fun j=>deriv (centroid (ν j)) s-
        PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s j):=by
    funext j
    simp only [hDerivShift,PrescribedExteriorTransport.sourcePointVelocity,
      ClusterCorrectedTransport.centers,hνShift,hVAt]
  have hFShift : (fun x=>V0 (s+s0)
      (Vortex.centroid (y0 (s+s0) 0) (y0 (s+s0) 1) (y0 (s+s0) 2) (y0 (s+s0) 3)+x))=
      (fun x=>Vn s (Vortex.centroid (y s 0) (y s 1) (y s 2) (y s 3)+x)):=by
    simp only [hVAt,hyShift]
  have hHN : SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν0) V0 (s+s0)=
      SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s:=by
    simp only [SourceExteriorNormIdentification.hessianNorm,MaterialStreamHessian.spatialHessian,
      MaterialStreamHessian.spatialJacobian,SourceExteriorNormIdentification.neighborhood,
      Function.uncurry_apply_pair,hVAt,ClusterCorrectedTransport.centers,hνShift]
  have hu : s+s0∈Ioo (0:ℝ) (s0+S):=⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  have hEnd0 : 0+τ*(s0+S)≤T:=by
    dsimp only [s0]
    rw [zero_add,mul_add,mul_div_cancel₀ _ hτ.ne']
    exact hEnd
  have hTimeShiftRaw (z:ℝ) : time 0 (Scales.tau q L n) (z+s0)=time tin (Scales.tau q L n) z:=hTimeShift z
  have hνShiftRaw (z:ℝ) (j:Fin 4):=hνShift z j
  dsimp only [ν0,ν,τ,d] at hνShiftRaw
  have hFixed:=hResidual (S:=s0+S) (tin:=0) hT hq hL hScale hδ hδmax hnN hU.le
    (by norm_num) hEnd0 hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
  obtain ⟨hVar,hWeighted,hY,hLocal,hExact,hOffset,hPatch⟩:=hFixed (s+s0) hu Z
    (by simpa only [hTimeShiftRaw] using hcarrier) (by simpa only [hTimeShiftRaw] using hCenters)
    r ell hr hell hrl hMargin
    (by simpa only [ClusterCorrectedTransport.centers,hνShiftRaw] using hsupp)
    (by simpa only [ClusterCorrectedTransport.centers,hνShiftRaw] using hsep)
    (Θ s) p hp (by simp only [p,sub_self,abs_zero];positivity) hξ
    ((hγShift s).trans (hChart s hsC))
  change HasDerivAt (fun z=>ForwardChart.meanAngle (Θ s)
    (CenteredChart.axesCLM (y0 z)).1.1 (CenteredChart.axesCLM (y0 z)).1.2)
    (coordinatePhaseRate p.1+SourceQuadraticPhaseDifference.phaseError p+
      SourcePhaseProjection.projected p (fun x=>V0 (s+s0)
        (Vortex.centroid (y0 (s+s0) 0) (y0 (s+s0) 1) (y0 (s+s0) 2) (y0 (s+s0) 3)+x))+
      HierarchySourcePhaseResidualC1.patch p (fun j=>deriv (centroid (ν0 j)) (s+s0)-
        PrescribedExteriorTransport.sourcePointVelocity strength (centers ν0) V0 (s+s0) j)) (s+s0) at hLocal
  have hLocalNative:=hLocal.scomp s ((hasDerivAt_id s).add_const s0)
  simp only [Function.comp_def,id_eq,one_smul,hγShift,hFShift,heShift] at hLocalNative
  have hChartAt : γ s=FullChartSmooth.inverseTuple p:=hChart s hsC
  have hPhys : γ s∈LocalChart.physicalDomain (Θ s):=by
    rw [hChartAt]
    exact LocalChart.inverseTuple_mem_physicalDomain (Θ s) p
      (LocalChart.source_box_mem_parameterDomain (Θ s) p hp
        (by simp only [p,sub_self,abs_zero];positivity))
  have hDom:=LocalChart.physical_subset_forwardDomain (Θ s) hPhys
  have hz:=((hγDnative.fst.fst.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
  have hw:=((hγDnative.fst.snd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
  have hAvg:=((ForwardChart.hasDerivAt_normalizedAngle hz hDom.2.1).add
    (ForwardChart.hasDerivAt_normalizedAngle hw hDom.2.2)).div_const 2
  have hEqD:=hLocalNative.unique hAvg |>.trans (hΘJet s hs).deriv.symm
  have hYNative:=hY.scomp s ((hasDerivAt_id s).add_const s0)
  change HasDerivAt (fun z=>y0 (z+s0)) ((1:ℝ) • (fun j=>centroidRate (ν0 j) un0 (s+s0))) s at hYNative
  simp only [one_smul,hyShift,hRateShift] at hYNative
  have hThetaExact : HasDerivAt Θ (coordinatePhaseRate p.1+
      SourceQuadraticPhaseDifference.phaseError p+
      SourcePhaseProjection.projected p
        (fun x=>Vn s (Vortex.centroid (y s 0) (y s 1) (y s 2) (y s 3)+x))+
      HierarchySourcePhaseResidualC1.patch p (fun j=>deriv (centroid (ν j)) s-
        PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s j)) s:=
    (hΘJet s hs).differentiableAt.hasDerivAt.congr_deriv hEqD.symm
  refine ⟨?_,?_,hYNative,hThetaExact,?_,hOffset,?_⟩
  · simpa only [ClusterCorrectedTransport.centers,hνShiftRaw] using hVar
  · change ∀j,Integrable (fun x:Plane=>ν0 j (s+s0) x • un0 (s+s0) x) volume at hWeighted
    simpa only [hνShift,hUnShift] using hWeighted
  · change deriv Θ s-coordinatePhaseRate p.1=_
    rw [hThetaExact.deriv]
    simp only [add_assoc,add_sub_cancel_left]
    rfl
  · change |HierarchySourcePhaseResidualC1.patch p (fun j=>deriv (centroid (ν0 j)) (s+s0)-
        PrescribedExteriorTransport.sourcePointVelocity strength (centers ν0) V0 (s+s0) j)|≤Cres*
      ((1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν0) V0 (s+s0))*
        (∑j,CorrectedEnergyStatic.variance (ν0 j (s+s0)))) at hPatch
    simpa only [heShift,hHN,hνShift] using hPatch

end EulerLean.Patch.HierarchySourceGlobalPhaseResidualC1
