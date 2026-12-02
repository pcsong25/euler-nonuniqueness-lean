import EulerLean.Patch.HierarchySourceBudgetParametersC1
import EulerLean.Patch.SourceNormalizedTransportC1
import EulerLean.Patch.TranslatedDiskInitialConcentration
import EulerLean.Scales.SourceEtaSmall
import EulerLean.Patch.HierarchyNormalizedSourceRegularityC1
import EulerLean.Patch.LiteralSourceCoefficientBudgetC1
import EulerLean.Patch.GivenExteriorFullConcentrationC1

/-!
# Actual whole-stopped hierarchy concentration from one prior choice of L

Source PDF pp.23--24,30--35,75--80. The source allowance is fixed
BEFORE the technical core threshold and concentration constant. Only
then is the provisional variance constant set to twice that constant,
and ONE large L gives every original margin, every core threshold, and
the actual strict literal budget. The same original canonical flow and
initial disks derive all normalized data, genuine coefficient L1 and
closed spatial/interior C1 exterior certificates before concentration.
No desired concentration, budget, regularity, phase or current norm is
supplied. Honest whole-stopped geometry, source chart, current coarse
carriers and provisional variance remain inputs. There is no stage
construction, preceding-age restart or main-theorem completion claim.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceConcentrationC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1 MaterialStreamHessian
open scoped ENNReal Topology

/-- Actual conclusions only; all norms and fields are the literal source ones. -/
def Concentration (η r C S : ℝ) (ν : Fin 4 → ℝ → Plane → ℝ)
    (un : ℝ → Plane → Plane) : Prop :=
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let H:=SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn
  (∀ s∈Icc (0:ℝ) S, ∀ i,
    0≤variance (ν i s) ∧ 0≤deficit η (ν i s) ∧
    variance (ν i s)+deficit η (ν i s)≤C*η^2 ∧
    Integrable (fun x:Plane=>ν i s x*‖x-centers ν i s‖^24) volume ∧
    0≤(∫ x:Plane,ν i s x*‖x-centers ν i s‖^24) ∧
    (∫ x:Plane,ν i s x*‖x-centers ν i s‖^24)≤C*(η*(1+s))^8 ∧
    (∀ᵐ x ∂(volume:Measure Plane),
      x∉Metric.closedBall (centers ν i s) (C*SupportScale.polynomialRadius η s) → ν i s x=0) ∧
    C*SupportScale.polynomialRadius η s≤C*(2:ℝ)^(2/5:ℝ)*η^(1/45:ℝ) ∧
    C*(2:ℝ)^(2/5:ℝ)*η^(1/45:ℝ)<r) ∧
  (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)), ∀ i,
    HasDerivAt (centers ν i) (TransportMoment.centroidRate (ν i) un s) s ∧
    ‖deriv (centers ν i) s-PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s i‖≤
      C*η^2*(1+H s))

theorem exists_one_large_L {q Cfr hStar sEnt CW cw : ℝ} (hq : 3≤q)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0 : 0≤hStar) (hEnt : 0≤sEnt) (hCW : 0≤CW) (hcw : 0<cw)
    (c B ε δ r : ℝ) (hcsep : 0<c) (hcsepmax : c≤1/2)
    (hB : 0≤B) (hε : 0<ε) (hδ : 0<δ) (hδmax : δ≤1/64)
    (hr : 0<r) (hrmax : r≤1/32) (degrees : Finset ℕ) (L₀ : ℝ) :
    let C0:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw Vortex.lambda
    ∃ η₀>0,η₀<1 ∧ ∃ C≥1,∃ L:ℝ,L₀≤L ∧ Real.log 8≤L ∧ Real.log 2≤3*Scales.alpha q*L ∧
      (∀ n:ℕ,0<Scales.eta q L n ∧ Scales.eta q L n<η₀ ∧ Scales.eta q L n<1) ∧
      (∀ n:ℕ,4*(Scales.d q L n*r)<δ*Scales.R L n) ∧ Scales.ScaleMarginsAt q L ∧
      (∀ m∈degrees,Scales.varianceMarginSup q L m<ε) ∧ Scales.distanceMarginSup q L<ε ∧
      (∑' n:ℕ,Scales.tau q L n*(1+Scales.ell q L n))<ε ∧
      (∀ n:ℕ,B*Scales.ReferenceBox.width q L n<1/16) ∧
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
    (∀ s ∈ Icc (0 : ℝ) S, |U s| ≤ 1/16) →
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
  let C0:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw Vortex.lambda
  have hC00 : 0≤C0:=by
    have hGap:=HierarchySourceBudgetSmallC1.allowance_gap hCfr hStar0 hEnt hCW hcw Vortex.lambda_pos
    have hShape0 : 0≤HierarchySourceDefectBoundC1.shapeConstant:=
      (by norm_num : (0:ℝ)≤1).trans HierarchySourceDefectBoundC1.one_le_shapeConstant
    dsimp only [C0]
    linarith only [hGap,hShape0]
  obtain ⟨η₀,hη₀,hη01,C,hC,hFull⟩:=GivenExteriorFullConcentrationC1.exists_constants
    (ι:=Fin 4) hr (by norm_num : (0:ℝ)<1/2) (by linarith) hC00 (by norm_num : (0:ℝ)≤2)
  have hCvar : 0≤2*C:=by linarith only [hC]
  obtain ⟨Lη,_,_,hEta⟩:=Scales.SourceEtaSmall.exists_threshold hq hη₀ L₀
  obtain ⟨L,hLower,hL8,hL2,hMargin,hMargins,hVarianceMargin,hDistance,hTime,hBox,hBudgetAll⟩:=
    HierarchySourceBudgetParametersC1.exists_one_large_L hq hCfr hStar0 hEnt hCW hcw
      (2*C) c B ε δ r hCvar hcsep hcsepmax hB hε hδ hδmax hr (by linarith) degrees (max L₀ Lη)
  have hEtaAll:=hEta L ((le_max_right _ _).trans hLower)
  refine ⟨η₀,hη₀,hη01,C,hC,L,(le_max_left _ _).trans hLower,hL8,hL2,hEtaAll,hMargin,
    hMargins,hVarianceMargin,hDistance,hTime,hBox,?_⟩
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
  intro hSupp A U V θ ξ hA hU hV hξ hchart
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
  have hBounds:=ExtendedSourceRotationBudget.bounds_of_total hS.le hC00 strength ν Vn O
    hBudget.2.1.aestronglyMeasurable (hBudget.2.2 S ⟨hS.le,le_rfl⟩).2.2.le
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

end EulerLean.Patch.HierarchySourceConcentrationC1
