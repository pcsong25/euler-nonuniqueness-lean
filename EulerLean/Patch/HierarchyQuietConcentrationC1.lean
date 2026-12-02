import EulerLean.Patch.HierarchySourceConcentrationC1
import EulerLean.Patch.HierarchyQuietUnstableFacesC1

/-!
# Quiet concentration with a fixed technical allowance before the reference box

Source PDF pp.33--35,68--69. The fixed source allowance and geometry choose
eta0/Crot BEFORE the provisional variance constant and quiet face width.
The stronger closed producer selects at any numeric Ccap above the quiet
baseline and retains its ENTIRE generic technical result before Cvar/B/L.
The actual quiet budget still fits the original smaller allowance. The
old theorem type is an exact specialization. Fixed ell=1/2 and Cinit=2
remain substantive; no larger inherited initial constant is substituted.
Only then is BRef=stableConstant(2*Crot)+1 fixed, followed by an arbitrary
prior threshold and ONE original large L before every cutoff/history.
On the SAME honest safe prefix, the original transport supplies actual
normalization/regularity/coefficient integrability before concentration.
No desired concentration, coefficient/budget/jet or quiet selection is an
input. Macro carriers, chart/core/variance stops remain honest hypotheses;
this is their conditional concentration improvement, not simultaneous
nonexit or a replacement of the finite-box argument.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietConcentrationC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1 MaterialStreamHessian
open HierarchySourceConcentrationC1 TransportMoment
open scoped ENNReal Topology

/-- OUTPUT only: the ENTIRE generic technical result at the SAME selected constants. -/
def TechnicalData (r C0 η₀ C:ℝ):Prop:=
  ∀ {η T : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 < T)
    (ε : (Fin 4) → ℝ) (μ : (Fin 4) → ℝ → Plane → ℝ) (μ₀ : (Fin 4) → Plane → ℝ)
    (_hε : ∀ i, ε i ^ 2 = 1) (_hεsum : ∑ i, ε i = 0)
    {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (_h1 : ∀ i, MemLp (μ₀ i) 1 volume) (_hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (_hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (_hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (_hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (_hc : ∀ i, HasCompactSupport (μ₀ i))
    (_hinit : ∀ i, variance (μ₀ i) + deficit η (μ₀ i) ≤ (2:ℝ) * η ^ 2)
    {spre : ℝ} (_hpre : 0 ≤ spre) (_htime : spre + T ≤ η ^ (-1 / 2 : ℝ))
    (_hinit24 : ∀ i, (∫ x : Plane, μ₀ i x * ‖x - (∫ y : Plane, μ₀ i y • y)‖ ^ 24) ≤
      (2:ℝ) * (η * (1 + spre)) ^ 8)
    (_hinitSupport : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, μ₀ i y • y)
        ((2:ℝ) * SupportScale.polynomialRadius η spre) → μ₀ i x = 0)
    (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (_hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) T ×ˢ univ))
    {U Ao Co : ℝ} (_hU : 0 ≤ U) (_hAo : 0 < Ao) (_hCo : 0 ≤ Co)
    (_hRange : 1 + 2*U*T ≤ Ao)
    (_hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
    (_hmod : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x-y‖ ≤ Ao →
      ‖u t x-u t y‖ ≤ Co * Osgood.osgoodModulus Ao ‖x-y‖)
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → (1/2:ℝ) ≤ ‖centers μ i t - centers μ j t‖)
    (_hVC : ∀ i, ContinuousOn (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
      {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (4*r)})
    (_hVSlice : ∀ i t, t ∈ Icc (0 : ℝ) T →
      ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u t)
        (Metric.ball (centers μ i t) (4*r)))
    (_hGC : ∀ i, ContinuousOn
      (fun p : ℝ × Plane => fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u p.1) p.2)
      {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (4*r)})
    (_hDiv : ∀ i t, t ∈ Icc (0 : ℝ) T → ∀ x ∈ Metric.ball (centers μ i t) (4*r),
      LinearMap.trace ℝ Plane (fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u t) x).toLinearMap = 0)
    (_hV : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
      {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)})
    (_hG : ∀ i, ContDiffOn ℝ 1
      (spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)))
      {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)})
    (A B H : ℝ → ℝ) {Ω : ℝ → ℝ}
    (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (_hAm : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hBm : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hHm : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) (_hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (_hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (_hsup : ∀ t ∈ Icc (0 : ℝ) T, A t + |Ω t| ≤ C0)
    (_hDA : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centers μ i t‖ < 2*r →
      ‖spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t,x)‖ ≤ A t)
    (_hDB : ∀ t ∈ Ioo (0 : ℝ) T, ∀ i j x, ‖x - centers μ j t‖ < 2*r →
      ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (PrescribedExteriorTransport.sourcePointVelocity ε (centers μ)
          (ClusterVarianceDynamics.exteriorField ε μ u) t i) (t,x)‖ ≤ B t)
    (_hDH : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x, ‖x - centers μ j t‖ < 2*r →
      ‖spatialHessian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t,x)‖ ≤ H t)
    (_hBudgetI : Integrable (RotationCost.budget A B H
      (fun t => (PrescribedExteriorTransport.sourceDefect ε μ (ClusterVarianceDynamics.exteriorField ε μ u) (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t : ℝ)) Ω)
      ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hBudget : (∫ t in 0..T, RotationCost.budget A B H
      (fun t => (PrescribedExteriorTransport.sourceDefect ε μ (ClusterVarianceDynamics.exteriorField ε μ u) (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t : ℝ)) Ω t) ≤ C0),
  (∀ t ∈ Icc (0 : ℝ) T, ∀ i,
    0 ≤ variance (μ i t) ∧ 0 ≤ deficit η (μ i t) ∧
    variance (μ i t) + deficit η (μ i t) ≤ C * η ^ 2 ∧
    Integrable (fun x : Plane => μ i t x * ‖x - centers μ i t‖ ^ 24) volume ∧
    0 ≤ (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ∧
    (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ≤ C * (η * (1 + spre + t)) ^ 8 ∧
    (∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) → μ i t x = 0) ∧
    C * SupportScale.polynomialRadius η (spre + t) ≤
      C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) ∧
    C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) < r) ∧
  (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i,
    HasDerivAt (centers μ i) (centroidRate (μ i) u t) t ∧
    ‖deriv (centers μ i) t - PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) (ClusterVarianceDynamics.exteriorField ε μ u) t i‖ ≤
      C * η ^ 2 * (1 + H t))

theorem exists_constants_with_allowance {q Cfr Ccap : ℝ} (hq : 3≤q)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hCap:HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda≤Ccap)
    (c ε δ r : ℝ) (hcsep : 0<c) (hcsepmax : c≤1/2)
    (hε : 0<ε) (hδ : 0<δ) (hδmax : δ≤1/64)
    (hr : 0<r) (hrmax : r≤1/32) (degrees : Finset ℕ) :
    let C0:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda
    ∃ η₀>0,η₀<1 ∧ ∃ C≥1,
    TechnicalData r Ccap η₀ C ∧
    let Cvar:=2*C
    let BRef:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∀ L₀ : ℝ, ∃ L:ℝ,L₀≤L ∧ Real.log 8≤L ∧ Real.log 2≤3*Scales.alpha q*L ∧
      (∀ n:ℕ,0<Scales.eta q L n ∧ Scales.eta q L n<η₀ ∧ Scales.eta q L n<1) ∧
      (∀ n:ℕ,4*(Scales.d q L n*r)<δ*Scales.R L n) ∧ Scales.ScaleMarginsAt q L ∧
      (∀ m∈degrees,Scales.varianceMarginSup q L m<ε) ∧ Scales.distanceMarginSup q L<ε ∧
      (∑' n:ℕ,Scales.tau q L n*(1+Scales.ell q L n))<ε ∧
      (∀ n:ℕ,BRef*Scales.ReferenceBox.width q L n<1/16) ∧
      (∀ n:ℕ,Scales.a q L n+2*Scales.d q L n≤δ*Scales.R L n/2) ∧
      ∀ {T : ℝ} (_hT : 0<T) (_hT1 : T≤1)
    {n N : ℕ} (_hnN : n ≤ N)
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
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (Z : ℝ → Plane) (_hZAC : AbsolutelyContinuousOnInterval Z 0 T)
    (_hZ1 : ContDiffOn ℝ 1 Z (Ioo 0 T))
    (_hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (_hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, centers (μ n) j t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (_hSame : ∀ t ∈ Ioo (0 : ℝ) T, ∀ k ∈ (Finset.range (N+1)).erase n, ∀ l : Fin 4,
      ∀ᵐ y ∂(volume : Measure Plane), μ k l t y ≠ 0 →
        ∀ j ∈ Finset.univ.erase l, ∀ᵐ z ∂(volume : Measure Plane),
          μ k j t z ≠ 0 → c*Scales.d q L k ≤ ‖y-z‖)
    (_hRadius : ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ‖centers (μ n) j t-Vortex.centroid (centers (μ n) 0 t) (centers (μ n) 1 t)
        (centers (μ n) 2 t) (centers (μ n) 3 t)‖ ≤ 2*Scales.d q L n)
    (_hVariance : ∀ t ∈ Icc (0 : ℝ) T, (∑ j, variance (μ n j t)) ≤ 8*C*(Scales.a q L n)^2)
    (b0 : Plane) (Uinit θinit : ℝ) (_hUinit : |Uinit| ≤ 1/16)
    (_hDisk : ∀ i, μ₀ n i =ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (b0+Scales.d q L n • CenteredGeometry.configuration 1 Uinit 0 θinit 0 i)),
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let S := T/τ
    let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
    let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
    let O:=fun s=>τ*SourceActionRotationC0.rotation τ d (μ n) (time 0 τ s)
    (∀ s ∈ Icc (0 : ℝ) S, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
    ∀ A U V θ : ℝ → ℝ, ∀ ξ : ℝ → Plane,
    (∀ s ∈ Icc (0 : ℝ) S, |A s-1| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, |U s| ≤ BRef*Scales.ReferenceBox.width q L n) →
    (∀ s ∈ Icc (0 : ℝ) S, |V s| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, ‖ξ s‖ ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, CenteredChart.axesCLM (fun j => centers ν j s)=
      FullChartSmooth.inverseTuple ((A s,U s,V s),(θ s,ξ s))) →
    AbsolutelyContinuousOnInterval O 0 S ∧
      Integrable (LiteralNormSourceSupport.budget r strength ν Vn O)
        ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      (∀ σ∈Icc (0:ℝ) S,
        BddAbove (SourceRotationBudget.instantaneous r ν Vn O '' Icc (0:ℝ) σ) ∧
        SourceRotationBudget.total σ r strength ν Vn O<C0 ∧
        ExtendedSourceRotationBudget.total σ r strength ν Vn O<ENNReal.ofReal C0) ∧
      Concentration (Scales.eta q L n) r C S ν un := by
  dsimp only
  let C0:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda
  have hQuiet0 : 0≤C0:=by
    have hh:=HierarchySourceBudgetSmallC1.allowance_gap hCfr
      (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤0)
      (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)<1) Vortex.lambda_pos
    have hs : 0≤HierarchySourceDefectBoundC1.shapeConstant:=
      (by norm_num : (0:ℝ)≤1).trans HierarchySourceDefectBoundC1.one_le_shapeConstant
    change 0≤HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda
    linarith only [hh,hs]
  have hC00:0≤Ccap:=hQuiet0.trans hCap
  obtain ⟨η₀,hη₀,hη01,C,hC,hFull⟩:=GivenExteriorFullConcentrationC1.exists_constants
    (ι:=Fin 4) hr (by norm_num : (0:ℝ)<1/2) (by linarith) hC00 (by norm_num : (0:ℝ)≤2)
  have hCvar : 0≤2*C:=by linarith only [hC]
  let BRef:=HierarchyQuietUnstableFacesC1.referenceConstant (2*C)
  have hB : 0≤BRef:=by
    have hShape : 0<HierarchySourceStableBoundC1.shapeConstant:=
      (Classical.choose_spec HierarchySourceShapeDynamicsC1.exists_bound).1
    have hOffset : 0≤HierarchySourceMidpointScaleC1.offsetConstant (2*C):=
      (sq_nonneg _).trans (le_max_right _ _)
    dsimp only [BRef,HierarchyQuietUnstableFacesC1.referenceConstant,
      HierarchySourceStableBoundC1.stableConstant]
    positivity
  refine ⟨η₀,hη₀,hη01,C,hC,hFull,?_⟩
  intro L₀
  obtain ⟨Lη,_,_,hEta⟩:=Scales.SourceEtaSmall.exists_threshold hq hη₀ L₀
  obtain ⟨LM,hLM⟩:=Filter.eventually_atTop.mp
    (Scales.ConcentricMarginParameters.eventually_margin hδ (12:ℝ))
  obtain ⟨L,hLower,hL8,hL2,hMargin,hMargins,hVarianceMargin,hDistance,hTime,hBox,hBudgetAll⟩:=
    HierarchySourceBudgetParametersC1.exists_one_large_L hq hCfr
      (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤0)
      (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)<1)
      (2*C) c BRef ε δ r hCvar hcsep hcsepmax hB hε hδ hδmax hr
      (by linarith) degrees (max (max L₀ Lη) LM)
  have hBase : max L₀ Lη≤L:=(le_max_left _ _).trans hLower
  have hEtaAll:=hEta L ((le_max_right _ _).trans hBase)
  have hLMargin:=hLM L ((le_max_right _ _).trans hLower)
  have hStatic (n:ℕ) : Scales.a q L n+2*Scales.d q L n≤δ*Scales.R L n/2:=by
    have hd:=Scales.d_pos q L n
    have ha : Scales.a q L n≤Scales.d q L n:=by
      dsimp only [Scales.a]
      exact (mul_le_mul_of_nonneg_left (hEtaAll n).2.2.le hd.le).trans_eq (mul_one _)
    have hD:=NonselfCentroidBallSpatial.d_le_h_mul_radius hq
      (Scales.L_pos_of_log_eight_le hL8).le n
    have hh:=mul_le_mul_of_nonneg_right hLMargin (Scales.R_pos L n).le
    nlinarith only [ha,hD,hh]
  refine ⟨L,(le_max_left _ _).trans hBase,hL8,hL2,hEtaAll,hMargin,hMargins,
    hVarianceMargin,hDistance,hTime,hBox,hStatic,?_⟩
  intro T hT hT1 n N hnN Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    Z hZAC hZ1 hcarrier hCenters hSame hRadius hVariance b0 Uinit θinit hUinit hDisk
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let S:=T/τ
  let η:=Scales.eta q L n
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let O:=fun s=>τ*SourceActionRotationC0.rotation τ d (μ n) (time 0 τ s)
  intro hSupp A U V θ ξ hA hUbox hV hξ hchart
  have hU (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) : |U s| ≤ 1/16 :=
    (hUbox s hs).trans (hBox n).le
  have hd : 0<d:=Scales.d_pos q L n
  have hτ : 0<τ:=Scales.tau_pos q L n
  have hS : 0<S:=div_pos hT hτ
  have hη : 0<η:=(hEtaAll n).1
  have hηη : η<η₀:=(hEtaAll n).2.1
  have hη1 : η≤1:=(hEtaAll n).2.2.le
  have hVar : ∀ t∈Icc (0:ℝ) T,(∑ j,variance (μ n j t))≤4*(2*C)*(Scales.a q L n)^2:=by
    intro t ht
    convert hVariance t ht using 1; ring
  have hBudget:=hBudgetAll hT hT1 hnN hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop
    hpos hmass hc hμ Z hZAC hZ1 hcarrier hCenters hSame hRadius hVar b0 Uinit θinit hUinit hDisk
    hSupp A U V θ ξ hA hU hV hξ hchart
  have hCore : Scales.a q L n/d=η:=by
    dsimp only [d,η,Scales.a]
    exact mul_div_cancel_left₀ _ (Scales.d_pos q L n).ne'
  let bInit:=fun i=>b0+d • CenteredGeometry.configuration 1 Uinit 0 θinit 0 i
  let ν₀:=fun i=>InitialClusterEnergy.translatedDensity η (d⁻¹ • bInit i)
  have hData:=SourceNormalizedTransportC1.source_data hT.le hd (Scales.Gamma_pos q L n)
    (Scales.a_pos q L n) (show τ=d^2/Scales.Gamma q L n from rfl)
    hflow hΩtr hΩ1 hΩTop (μ n) (μ₀ n) (htr n hnN) (hμ n hnN) bInit hDisk
  rw [hCore] at hData
  have hNF : Flow.IsInvertibleRegularLagrangianFlowOn S un
      (CanonicalSpatialFlowScaling.flowMap d (Scales.Gamma q L n) X)
      (CanonicalSpatialFlowScaling.flowMap d (Scales.Gamma q L n) Y):=hData.1
  have hNT : ∀ i,Flow.ExactTransportOn S (ν i) (ν₀ i)
      (CanonicalSpatialFlowScaling.flowMap d (Scales.Gamma q L n) X):=hData.2.1
  have hNJ:=hData.2.2.1
  have hProps:=hData.2.2.2.2.1
  have huC : ContinuousOn (Function.uncurry un) (Icc (0:ℝ) S ×ˢ univ):=hData.2.2.2.2.2.1
  obtain ⟨Us,hUs,Ao,hAo,Co,hCo,hRange,hspeed,hmod⟩:=hData.2.2.2.2.2.2
  have huASM : AEStronglyMeasurable (Function.uncurry un)
      (((volume:Measure ℝ).restrict (Icc 0 S)).prod (volume:Measure Plane)):=by
    simpa only [←Measure.prod_restrict,Measure.restrict_univ] using
      huC.aestronglyMeasurable (μ:=(volume:Measure ℝ).prod (volume:Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  have hsep (s:ℝ) (hs:s∈Icc (0:ℝ) S) (i j:Fin 4) (hij:i≠j) :
      (1/2:ℝ)≤‖centers ν i s-centers ν j s‖:=by
    have hrec:=OffsetErrors.configuration_reconstruction (fun j=>centers ν j s)
    have hi:=congrFun hrec i
    have hj:=congrFun hrec j
    rw [hchart s hs] at hi hj
    have he : centers ν i s-centers ν j s=
        CenteredGeometry.configuration (A s) (U s) (V s) (θ s) (ξ s) i-
        CenteredGeometry.configuration (A s) (U s) (V s) (θ s) (ξ s) j:=by
      rw [←hi,←hj]
      exact add_sub_add_left_eq_sub _ _ _
    rw [he]
    exact (CenteredGeometry.source_box_geometry _ _ _ _ _ (hA s hs) (hU s hs) (hV s hs) (hξ s hs)).2.2 i j hij
  obtain ⟨hVC,hSlice,hGC,hHC,hDC,hReceive,hOpen,hV1,hG1,hReceive1⟩:=
    HierarchyNormalizedSourceRegularityC1.properties hT hL8 hδ.le hδmax hr hnN (hMargin n) strength
      hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hc hμ Z hZAC hZ1 hcarrier hCenters
  have hSpatialTube (s:ℝ) (hs:s∈Icc (0:ℝ) S) (i:Fin 4) (x:Plane)
      (hx:x∈Metric.closedBall (centers ν i s) (2*r)):=
    hReceive s hs i x (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith : 2*r<4*r)))
  have hMaterialTube (s:ℝ) (hs:s∈Ioo (0:ℝ) S) (i:Fin 4) (x:Plane)
      (hx:x∈Metric.closedBall (centers ν i s) (2*r)):=
    hReceive1 s hs i x (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith : 2*r<3*r)))
  obtain ⟨hAm,hBm,hHm,hA0,hB0,hH0,hDA,hDB,hDH,_⟩:=
    LiteralSourceCoefficientBudgetC1.coefficient_certificates hr hS (by norm_num : (0:ℝ)<1/2)
      strength hNF hNT (fun i=>(hProps i).1 1) (fun i=>(hProps i).2.1) hNJ huASM hUs hspeed
      (fun s hs i j hji=>hsep s hs i j hji.symm) hVC
      (fun s hs=>(hSlice s hs).1) (fun s hs=>(hSlice s hs).2) hGC hHC hSpatialTube
      hOpen hG1 hMaterialTube hBudget.1 hBudget.2.1
  have hBudgetCap:=((hBudget.2.2 S ⟨hS.le,le_rfl⟩).2.2.le).trans
    (ENNReal.ofReal_le_ofReal hCap)
  have hBounds:=ExtendedSourceRotationBudget.bounds_of_total hS.le hC00 strength ν Vn O
    hBudget.2.1.aestronglyMeasurable hBudgetCap
  have hεsign (i:Fin 4) : strength i^2=1:=by fin_cases i <;> norm_num [strength]
  have hεsum : ∑ i:Fin 4,strength i=0:=by simp [strength,Fin.sum_univ_succ]
  have hInitial (i:Fin 4):=TranslatedDiskInitialConcentration.source_bounds hη hη1 (d⁻¹ • bInit i)
  have hTime : (0:ℝ)+S≤η^(-1/2:ℝ):=by
    rw [zero_add]
    exact (div_le_div_of_nonneg_right hT1 hτ.le).trans (hMargins.physicalTimeInSupportInterval n)
  have hFullActual:=hFull hη hηη hS strength ν ν₀ hεsign hεsum hNF hNT
    (fun i=>(hProps i).1 1) (fun i=>(hProps i).1 ⊤)
    (fun i=>Eventually.of_forall fun x=>((hProps i).2.2.1 x).1)
    (fun i=>Eventually.of_forall fun x=>((hProps i).2.2.1 x).2)
    (fun i=>(hProps i).2.2.2) (fun i=>(hProps i).2.1) (fun i=>(hInitial i).1)
    (spre:=0) (by norm_num) hTime
    (fun i=>by simpa only [ν₀,CorrectedEnergyStatic.center,add_zero,mul_one] using
      ((hInitial i).2.2.2.2.2 0 (by norm_num)).1)
    (fun i=>Eventually.of_forall ((hInitial i).2.2.2.2.2 0 (by norm_num)).2)
    hNJ huC hUs hAo hCo hRange.le hspeed hmod hsep
    (fun i=>hVC.mono (fun p hp=>⟨hp.1,mem_univ _⟩))
    (fun i s hs=>(hSlice s hs).2.mono (fun x hx=>hReceive s hs i x hx))
    (fun i=>hGC.mono (fun p hp=>⟨hp.1,hReceive p.1 hp.1 i p.2 hp.2⟩))
    (fun i s hs x hx=>(hDC (s,x) ⟨hs,hReceive s hs i x hx⟩).1)
    (fun i=>hV1.mono (fun p hp=>hReceive1 p.1 hp.1 i p.2 hp.2))
    (fun i=>hG1.mono (fun p hp=>hReceive1 p.1 hp.1 i p.2 hp.2))
    (SourceExteriorNormIdentification.spatialNorm (2*r) (centers ν) Vn)
    (SourceExteriorNormIdentification.materialNorm (2*r) strength (centers ν) Vn)
    (SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn)
    hBudget.1 hAm hBm hHm hA0 hB0 hH0 hBounds.2.2.2.1 hDA hDB hDH hBudget.2.1 hBounds.2.2.2.2.2
  refine ⟨hBudget.1,hBudget.2.1,hBudget.2.2,?_⟩
  simpa only [Concentration,zero_add,add_zero] using hFullActual


theorem exists_constants {q Cfr : ℝ} (hq : 3≤q)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (c ε δ r : ℝ) (hcsep : 0<c) (hcsepmax : c≤1/2)
    (hε : 0<ε) (hδ : 0<δ) (hδmax : δ≤1/64)
    (hr : 0<r) (hrmax : r≤1/32) (degrees : Finset ℕ) :
    let C0:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda
    ∃ η₀>0,η₀<1 ∧ ∃ C≥1,
    let Cvar:=2*C
    let BRef:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∀ L₀ : ℝ, ∃ L:ℝ,L₀≤L ∧ Real.log 8≤L ∧ Real.log 2≤3*Scales.alpha q*L ∧
      (∀ n:ℕ,0<Scales.eta q L n ∧ Scales.eta q L n<η₀ ∧ Scales.eta q L n<1) ∧
      (∀ n:ℕ,4*(Scales.d q L n*r)<δ*Scales.R L n) ∧ Scales.ScaleMarginsAt q L ∧
      (∀ m∈degrees,Scales.varianceMarginSup q L m<ε) ∧ Scales.distanceMarginSup q L<ε ∧
      (∑' n:ℕ,Scales.tau q L n*(1+Scales.ell q L n))<ε ∧
      (∀ n:ℕ,BRef*Scales.ReferenceBox.width q L n<1/16) ∧
      (∀ n:ℕ,Scales.a q L n+2*Scales.d q L n≤δ*Scales.R L n/2) ∧
      ∀ {T : ℝ} (_hT : 0<T) (_hT1 : T≤1)
    {n N : ℕ} (_hnN : n ≤ N)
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
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (Z : ℝ → Plane) (_hZAC : AbsolutelyContinuousOnInterval Z 0 T)
    (_hZ1 : ContDiffOn ℝ 1 Z (Ioo 0 T))
    (_hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (_hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, centers (μ n) j t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (_hSame : ∀ t ∈ Ioo (0 : ℝ) T, ∀ k ∈ (Finset.range (N+1)).erase n, ∀ l : Fin 4,
      ∀ᵐ y ∂(volume : Measure Plane), μ k l t y ≠ 0 →
        ∀ j ∈ Finset.univ.erase l, ∀ᵐ z ∂(volume : Measure Plane),
          μ k j t z ≠ 0 → c*Scales.d q L k ≤ ‖y-z‖)
    (_hRadius : ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ‖centers (μ n) j t-Vortex.centroid (centers (μ n) 0 t) (centers (μ n) 1 t)
        (centers (μ n) 2 t) (centers (μ n) 3 t)‖ ≤ 2*Scales.d q L n)
    (_hVariance : ∀ t ∈ Icc (0 : ℝ) T, (∑ j, variance (μ n j t)) ≤ 8*C*(Scales.a q L n)^2)
    (b0 : Plane) (Uinit θinit : ℝ) (_hUinit : |Uinit| ≤ 1/16)
    (_hDisk : ∀ i, μ₀ n i =ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (b0+Scales.d q L n • CenteredGeometry.configuration 1 Uinit 0 θinit 0 i)),
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let S := T/τ
    let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
    let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
    let O:=fun s=>τ*SourceActionRotationC0.rotation τ d (μ n) (time 0 τ s)
    (∀ s ∈ Icc (0 : ℝ) S, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
    ∀ A U V θ : ℝ → ℝ, ∀ ξ : ℝ → Plane,
    (∀ s ∈ Icc (0 : ℝ) S, |A s-1| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, |U s| ≤ BRef*Scales.ReferenceBox.width q L n) →
    (∀ s ∈ Icc (0 : ℝ) S, |V s| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, ‖ξ s‖ ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, CenteredChart.axesCLM (fun j => centers ν j s)=
      FullChartSmooth.inverseTuple ((A s,U s,V s),(θ s,ξ s))) →
    AbsolutelyContinuousOnInterval O 0 S ∧
      Integrable (LiteralNormSourceSupport.budget r strength ν Vn O)
        ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      (∀ σ∈Icc (0:ℝ) S,
        BddAbove (SourceRotationBudget.instantaneous r ν Vn O '' Icc (0:ℝ) σ) ∧
        SourceRotationBudget.total σ r strength ν Vn O<C0 ∧
        ExtendedSourceRotationBudget.total σ r strength ν Vn O<ENNReal.ofReal C0) ∧
      Concentration (Scales.eta q L n) r C S ν un := by
  dsimp only
  obtain ⟨η0,hη0,hη01,C,hC,_hTechnical,hAll⟩:=exists_constants_with_allowance
    hq hCfr (le_refl _) c ε δ r hcsep hcsepmax hε hδ hδmax hr hrmax degrees
  exact ⟨η0,hη0,hη01,C,hC,hAll⟩

end EulerLean.Patch.HierarchyQuietConcentrationC1
