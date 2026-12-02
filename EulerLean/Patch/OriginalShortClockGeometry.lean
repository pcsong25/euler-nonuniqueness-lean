import EulerLean.Patch.CanonicalQuietStopMonitorsC1
import EulerLean.Patch.SourceCenteredCarrierScalingC1
import EulerLean.Patch.HierarchyQuietOtherStopsC1
import EulerLean.Scales.SourceComparisonShortClock
import EulerLean.Patch.HierarchySourceDefectErrorBudgetC1

/-! Original unprocessed geometry at the SAME technical witness. Absolute chart bounds only. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalShortClockGeometry
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic TransportMoment
open Vortex ConfigurationField SourceNormalizationJetsC1 MaterialStreamHessian
open HierarchySourceConcentrationC1
open scoped ENNReal Topology

/-- A universal rate bound on the literal compact source box. -/
theorem exists_rate_bound : ∃ M:ℝ,1≤M ∧ ∀A U V:ℝ,
    |A-1|≤1/16→|U|≤1/16→|V|≤1/16→|coordinateRate (A,U,V)|≤M:=by
  have hc:ContinuousOn coordinateRate smallSaddleBox:=by
    intro p hp
    exact (coordinateRate_smallChart_smooth_pos p.1 p.2.1 p.2.2
      (abs_le.mpr ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩)
      (abs_le.mpr ⟨by linarith [hp.2.1.1],hp.2.1.2⟩)
      (abs_le.mpr ⟨by linarith [hp.2.2.1],hp.2.2.2⟩)).1.continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩:=isCompact_smallSaddleBox.exists_bound_of_continuousOn hc
  refine ⟨max D 1,le_max_right _ _,?_⟩
  intro A U V hA hU hV
  have hp:(A,U,V)∈smallSaddleBox:=
    ⟨⟨by linarith only [(abs_le.mp hA).1],by linarith only [(abs_le.mp hA).2]⟩,
      ⟨by linarith only [(abs_le.mp hU).1],(abs_le.mp hU).2⟩,
      ⟨by linarith only [(abs_le.mp hV).1],(abs_le.mp hV).2⟩⟩
  have hb:|coordinateRate (A,U,V)|≤D:=by simpa only [Real.norm_eq_abs] using hD (A,U,V) hp
  exact hb.trans (le_max_left _ _)

noncomputable def rateConstant : ℝ:=Classical.choose exists_rate_bound

theorem rateConstant_spec : 1≤rateConstant ∧ ∀A U V:ℝ,
    |A-1|≤1/16→|U|≤1/16→|V|≤1/16→|coordinateRate (A,U,V)|≤rateConstant:=
  Classical.choose_spec exists_rate_bound

private theorem ac_increment_bound {f:ℝ→ℝ} {S K:ℝ} (hS:0≤S)
    (hf:AbsolutelyContinuousOnInterval f 0 S)
    (hd:∀s∈Ioo (0:ℝ) S,|deriv f s|≤K):
    ∀σ∈Icc (0:ℝ) S,|f σ-f 0|≤σ*K:=by
  intro σ hσ
  have hSub:uIcc (0:ℝ) σ⊆uIcc 0 S:=by
    simpa only [uIcc_of_le hσ.1,uIcc_of_le hS] using Icc_subset_Icc le_rfl hσ.2
  have hI:=(hf.mono hSub).intervalIntegrable_deriv
  have hAE:∀ᵐs∂((volume:Measure ℝ).restrict (Icc 0 σ)),‖deriv f s‖≤K:=by
    rw [←Measure.restrict_congr_set (μ:=volume) (s:=Ioo 0 σ) (t:=Icc 0 σ) Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simpa only [Real.norm_eq_abs] using hd s ⟨hs.1,hs.2.trans_le hσ.2⟩
  have hCmp:=intervalIntegral.integral_mono_ae_restrict hσ.1 hI.norm
    (intervalIntegrable_const (c:=K)) hAE
  have hn:=intervalIntegral.norm_integral_le_integral_norm (f:=deriv f) (μ:=volume) hσ.1
  rw [(hf.mono hSub).integral_deriv_eq_sub] at hn
  simpa only [Real.norm_eq_abs,intervalIntegral.integral_const,sub_zero,smul_eq_mul] using hn.trans hCmp

/-- Apply the already selected concentration witness; no new C or scale is chosen. -/
theorem concentration_at {q L Cfr Ccap eta0 C c δ r : ℝ}
    (hq : 3≤q) (hL8 : Real.log 8≤L) (hL2 : Real.log 2≤3*Scales.alpha q*L)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hCap : HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 lambda≤Ccap)
    (hC : 1≤C) (hcsep : 0<c) (hcsepmax : c≤1/2)
    (hδ : 0<δ) (hδmax : δ≤1/64) (hr : 0<r) (hrmax : r≤1/32)
    (hTechnical : HierarchyQuietConcentrationC1.TechnicalData r Ccap eta0 C)
    (hMargins : Scales.ScaleMarginsAt q L)
    (hEtaAll : ∀n:ℕ,0<Scales.eta q L n ∧ Scales.eta q L n<eta0 ∧ Scales.eta q L n<1)
    (hMargin : ∀n:ℕ,4*(Scales.d q L n*r)<δ*Scales.R L n)
    (hSmall : ∀n:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient (2*C) c*
      Scales.SourceErrorSmall.cost q L n<1)
    {T : ℝ} (hT : 0<T) (hT1 : T≤1)
    {n N : ℕ} (hnN : n ≤ N)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hpos : ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ k j x)
    (hmass : ∀ k ≤ N, ∀ j, (∫ x : Plane, μ₀ k j x)=1)
    (hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (Z : ℝ → Plane) (hZAC : AbsolutelyContinuousOnInterval Z 0 T)
    (hZ1 : ContDiffOn ℝ 1 Z (Ioo 0 T))
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, centers (μ n) j t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hSame : ∀ t ∈ Ioo (0 : ℝ) T, ∀ k ∈ (Finset.range (N+1)).erase n, ∀ l : Fin 4,
      ∀ᵐ y ∂(volume : Measure Plane), μ k l t y ≠ 0 →
        ∀ j ∈ Finset.univ.erase l, ∀ᵐ z ∂(volume : Measure Plane),
          μ k j t z ≠ 0 → c*Scales.d q L k ≤ ‖y-z‖)
    (hRadius : ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ‖centers (μ n) j t-Vortex.centroid (centers (μ n) 0 t) (centers (μ n) 1 t)
        (centers (μ n) 2 t) (centers (μ n) 3 t)‖ ≤ 2*Scales.d q L n)
    (hVariance : ∀ t ∈ Icc (0 : ℝ) T, (∑ j, variance (μ n j t)) ≤ 8*C*(Scales.a q L n)^2)
    (b0 : Plane) (Uinit θinit : ℝ) (hUinit : |Uinit| ≤ 1/16)
    (hDisk : ∀ i, μ₀ n i =ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (b0+Scales.d q L n • CenteredGeometry.configuration 1 Uinit 0 θinit 0 i)) :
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
        SourceRotationBudget.total σ r strength ν Vn O<Ccap ∧
        ExtendedSourceRotationBudget.total σ r strength ν Vn O<ENNReal.ofReal Ccap) ∧
      Concentration (Scales.eta q L n) r C S ν un := by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let S:=T/τ
  let η:=Scales.eta q L n
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let O:=fun s=>τ*SourceActionRotationC0.rotation τ d (μ n) (time 0 τ s)
  have hCvar : 0≤2*C:=by linarith only [hC]
  have hCpos : 0<Ccap:=by
    have hGap:=HierarchySourceBudgetSmallC1.allowance_gap hCfr (le_refl (0:ℝ))
      (le_refl (0:ℝ)) (le_refl (0:ℝ)) zero_lt_one lambda_pos
    have hShape0:0≤HierarchySourceDefectBoundC1.shapeConstant:=
      zero_le_one.trans HierarchySourceDefectBoundC1.one_le_shapeConstant
    linarith only [hGap,hCap,hShape0]
  have hC00 : 0≤Ccap:=hCpos.le
  intro hSupp A U V θ ξ hA hU hV hξ hchart
  have hd : 0<d:=Scales.d_pos q L n
  have hτ : 0<τ:=Scales.tau_pos q L n
  have hS : 0<S:=div_pos hT hτ
  have hη : 0<η:=(hEtaAll n).1
  have hηη : η<eta0:=(hEtaAll n).2.1
  have hη1 : η≤1:=(hEtaAll n).2.2.le
  have hVar : ∀ t∈Icc (0:ℝ) T,(∑ j,variance (μ n j t))≤4*(2*C)*(Scales.a q L n)^2:=by
    intro t ht
    convert hVariance t ht using 1; ring
  have hTotal:=HierarchySourceTotalBudgetC1.bound hT hT1 hq hL8 hL2 hδ hδmax hCvar hr
    (hrmax.trans (by norm_num : (1/32:ℝ)≤1/16)) hcsep hcsepmax hnN (hMargin n)
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    Z hZAC hZ1 hcarrier hCenters hSame hRadius hVar b0 Uinit θinit hUinit hDisk
    hSupp A U V θ ξ hA hU hV hξ hchart
  have hBudget : AbsolutelyContinuousOnInterval O 0 S ∧
      Integrable (LiteralNormSourceSupport.budget r strength ν Vn O)
        ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      ∀σ∈Icc (0:ℝ) S,
        BddAbove (SourceRotationBudget.instantaneous r ν Vn O '' Icc (0:ℝ) σ) ∧
        SourceRotationBudget.total σ r strength ν Vn O<Ccap ∧
        ExtendedSourceRotationBudget.total σ r strength ν Vn O<ENNReal.ofReal Ccap:=by
    refine ⟨hTotal.1,hTotal.2.1,?_⟩
    intro σ hσ
    have hClock : τ*σ≤T:=by
      have hh : τ*σ≤τ*(T/τ):=mul_le_mul_of_nonneg_left hσ.2 hτ.le
      simpa only [mul_div_cancel₀ _ hτ.ne'] using hh
    have hn:=HierarchySourceBudgetSmallC1.numeric_bound (Uinit:=Uinit) n hq (Scales.L_pos_of_log_eight_le hL8).le
      hCvar hcsep ⟨hT.le,hT1⟩ hσ.1 hClock (hU σ hσ)
    have hGap:=HierarchySourceBudgetSmallC1.allowance_gap hCfr (le_refl (0:ℝ))
      (le_refl (0:ℝ)) (le_refl (0:ℝ)) zero_lt_one lambda_pos
    have hNumlt : 2+HierarchySourceDefectBoundC1.shapeConstant/24+
        HierarchySourceBudgetSmallC1.remainderCoefficient (2*C) c*Scales.SourceErrorSmall.cost q L n<Ccap:=by
      linarith only [hSmall n,hGap,hCap]
    have hReal : SourceRotationBudget.total σ r strength ν Vn O<Ccap:=
      ((hTotal.2.2 σ hσ).2.trans hn).trans_lt hNumlt
    refine ⟨(hTotal.2.2 σ hσ).1,hReal,?_⟩
    rw [FiniteSourceBudgetEquivalence.total_eq_ofReal hσ.1 strength ν Vn O
      (hTotal.2.1.mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl hσ.2) le_rfl))
      (hTotal.2.2 σ hσ).1]
    exact (ENNReal.ofReal_lt_ofReal_iff hCpos).mpr hReal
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
  have hFullActual:=hTechnical hη hηη hS strength ν ν₀ hεsign hεsum hNF hNT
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

/-- Direct p35 clock payment under the absolute chart, without a quiet U bound. -/
theorem defect_prefix {T q L δ Cvar r : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hCvar : 0 ≤ Cvar) (hr : 0 < r) (hrmax : r ≤ 1/16)
    {n N : ℕ} (hnN : n ≤ N) (hMargin : 4*(Scales.d q L n*r) < δ*Scales.R L n)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hpos : ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ k j x)
    (hmass : ∀ k ≤ N, ∀ j, (∫ x : Plane, μ₀ k j x)=1)
    (hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (Z : ℝ → Plane) (hZ : ContinuousOn Z (Icc (0 : ℝ) T))
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, centers (μ n) j t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hRadius : ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ‖centers (μ n) j t-Vortex.centroid (centers (μ n) 0 t) (centers (μ n) 1 t)
        (centers (μ n) 2 t) (centers (μ n) 3 t)‖ ≤ 2*Scales.d q L n)
    (hVariance : ∀ t ∈ Icc (0 : ℝ) T, (∑ j, variance (μ n j t)) ≤ 4*Cvar*(Scales.a q L n)^2)
    (C : Plane) (Uinit θinit : ℝ) (_hUinit : |Uinit| ≤ 1/16)
    (hDisk : ∀ i, μ₀ n i =ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (C+Scales.d q L n • CenteredGeometry.configuration 1 Uinit 0 θinit 0 i)) :
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let S := T/τ
    let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
    let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
    let O:=fun s=>τ*SourceActionRotationC0.rotation τ d (μ n) (time 0 τ s)
    let Wn:=fun s=>(PrescribedExteriorTransport.sourceDefect strength ν Vn
      (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) O s:ℝ)
    let Xbudget:=HierarchySourceMidpointScaleC1.offsetConstant Cvar*
      Scales.h L^(2*Scales.beta q-1)*Scales.R L n^(4*Scales.alpha q)
    let Ebudget:=4*Cvar*(8192+256)*(Scales.eta q L n)^2
    (∀ s ∈ Icc (0 : ℝ) S, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
    ∀ A U V θ : ℝ → ℝ, ∀ ξ : ℝ → Plane,
    (∀ s ∈ Icc (0 : ℝ) S, |A s-1| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, |U s| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, |V s| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, ‖ξ s‖ ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, CenteredChart.axesCLM (fun j => centers ν j s)=
      FullChartSmooth.inverseTuple ((A s,U s,V s),(θ s,ξ s))) →
    Integrable Wn ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable (fun s=>|U s|) ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable (fun s=>|V s|) ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      ∀σ∈Icc (0:ℝ) S,
        (∫s in 0..σ,|U s|)≤σ/16 ∧ (∫s in 0..σ,|V s|)≤σ/16 ∧
        (∫s in 0..σ,Wn s)≤HierarchySourceDefectBoundC1.shapeConstant*(σ/8+Xbudget)+
          256*Scales.h L^Scales.beta q*T+Ebudget/τ := by
  dsimp only
  let Xbudget:=HierarchySourceMidpointScaleC1.offsetConstant Cvar*
    Scales.h L^(2*Scales.beta q-1)*Scales.R L n^(4*Scales.alpha q)
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let S:=T/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  have hd : 0<d:=Scales.d_pos q L n
  have hτ : 0<τ:=Scales.tau_pos q L n
  have hS : 0≤S:=div_nonneg hT.le hτ.le
  intro hSupp A U V θ ξ hA hU hV hξ hchart
  let AP:=fun t=>A (t/τ)
  let UP:=fun t=>U (t/τ)
  let VP:=fun t=>V (t/τ)
  let ΘP:=fun t=>θ (t/τ)
  let ΞP:=fun t=>ξ (t/τ)
  have hInv (t:ℝ) (ht:t∈Icc (0:ℝ) T) : t/τ∈Icc (0:ℝ) S:=
    ⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
  have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) S) : time 0 τ s∈Icc (0:ℝ) T:=by
    change 0≤0+τ*s ∧ 0+τ*s≤T
    refine ⟨add_nonneg le_rfl (mul_nonneg hτ.le hs.1),?_⟩
    have hh:=mul_le_mul_of_nonneg_left hs.2 hτ.le
    simpa only [S,mul_div_cancel₀ _ hτ.ne',zero_add] using hh
  have hCancel (s:ℝ) : time 0 (Scales.tau q L n) s/(Scales.tau q L n)=s:=by
    simp only [time,zero_add,mul_div_cancel_left₀ _ (Scales.tau_pos q L n).ne']
  have hCancelInv (t:ℝ) : time 0 τ (t/τ)=t:=by
    simp only [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hC (s:ℝ) (hs:s∈Icc (0:ℝ) S) (j:Fin 4) :
      centers ν j s=d⁻¹ • centers (μ n) j (time 0 τ s):=by
    have hh:=SourceNormalizedMidpointC1.at_time hd hflow (htr n hnN) (hTop n hnN) (hTime s hs)
      (fun _=>Z (time 0 τ s)+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n)
      (hcarrier _ (hTime s hs) n hnN)
    exact (hh.1 j).2.2
  have hAP (t:ℝ) (ht:t∈Icc (0:ℝ) T) : |AP t-1|≤1/16:=hA _ (hInv t ht)
  have hUP (t:ℝ) (ht:t∈Icc (0:ℝ) T) : |UP t|≤1/16:=hU _ (hInv t ht)
  have hVP (t:ℝ) (ht:t∈Icc (0:ℝ) T) : |VP t|≤1/16:=hV _ (hInv t ht)
  have hΞP (t:ℝ) (ht:t∈Icc (0:ℝ) T) : ‖ΞP t‖≤1/16:=hξ _ (hInv t ht)
  have hChartP (t:ℝ) (ht:t∈Icc (0:ℝ) T) : CenteredChart.axesCLM
      (fun j=>d⁻¹ • centers (μ n) j t)=FullChartSmooth.inverseTuple ((AP t,UP t,VP t),(ΘP t,ΞP t)):=by
    have hh:=hchart _ (hInv t ht)
    have heq : (fun j=>centers ν j (t/τ))=(fun j=>d⁻¹ • centers (μ n) j t):=by
      funext j
      rw [hC _ (hInv t ht),hCancelInv]
    rw [heq] at hh
    exact hh
  have hSepP (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i j:Fin 4) (hji:j≠i) :
      (1/2:ℝ)≤‖d⁻¹ • centers (μ n) i t-d⁻¹ • centers (μ n) j t‖:=by
    have hrec:=OffsetErrors.configuration_reconstruction (fun k=>d⁻¹ • centers (μ n) k t)
    have hi:=congrFun hrec i
    have hj:=congrFun hrec j
    rw [hChartP t ht] at hi hj
    have hDiff : d⁻¹ • centers (μ n) i t-d⁻¹ • centers (μ n) j t=
        CenteredGeometry.configuration (AP t) (UP t) (VP t) (ΘP t) (ΞP t) i-
          CenteredGeometry.configuration (AP t) (UP t) (VP t) (ΘP t) (ΞP t) j:=by
      rw [←hi,←hj]
      exact add_sub_add_left_eq_sub _ _ _
    rw [hDiff]
    exact (CenteredGeometry.source_box_geometry _ _ _ _ _ (hAP t ht) (hUP t ht) (hVP t ht) (hΞP t ht)).2.2 i j hji.symm
  have hBudget:=HierarchySourceDefectErrorBudgetC1.prefix_bounds hT hT1 hq hL hScale hδ hδmax hr hrmax
    hCvar hnN hMargin hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ hZ
    hcarrier hCenters AP UP VP ΘP ΞP hAP hUP hVP hΞP hChartP hSepP hRadius hVariance
    C Uinit 0 θinit hDisk hSupp
  simp only [UP,VP,ΞP,τ,hCancel] at hBudget
  obtain ⟨hWI,hUI,hVI,_hXI,_hEI,hPref⟩:=hBudget
  refine ⟨hWI,hUI,hVI,?_⟩
  intro σ hσ
  have hSub:Icc (0:ℝ) σ⊆Icc 0 S:=Icc_subset_Icc le_rfl hσ.2
  have hInt {f:ℝ→ℝ} (hf:Integrable f ((volume:Measure ℝ).restrict (Icc 0 S))):
      IntervalIntegrable f volume 0 σ:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1).mpr (hf.mono_measure (Measure.restrict_mono hSub le_rfl))
  have hUB:(∫s in 0..σ,|U s|)≤σ/16:=by
    have hb:=intervalIntegral.integral_mono_on hσ.1 (hInt hUI) (intervalIntegrable_const (c:=(1/16:ℝ)))
      (fun s hs=>hU s (hSub hs))
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,div_eq_mul_inv,one_div,one_mul] using hb
  have hVB:(∫s in 0..σ,|V s|)≤σ/16:=by
    have hb:=intervalIntegral.integral_mono_on hσ.1 (hInt hVI) (intervalIntegrable_const (c:=(1/16:ℝ)))
      (fun s hs=>hV s (hSub hs))
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,div_eq_mul_inv,one_div,one_mul] using hb
  refine ⟨hUB,hVB,?_⟩
  have hc:0≤HierarchySourceDefectBoundC1.shapeConstant:=
    zero_le_one.trans HierarchySourceDefectBoundC1.one_le_shapeConstant
  have hb: (∫s in 0..σ,|U s|)+(∫s in 0..σ,|V s|)+Xbudget≤σ/8+Xbudget:=by
    linarith only [hUB,hVB]
  exact ((hPref σ hσ).2.2.2).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb hc) le_rfl) le_rfl)

/-- Absolute source-chart stops suffice at the selected C; no narrow quiet U premise. -/
theorem on_original_history {q L Cfr Ccap eta0 C c δ r : ℝ}
    (hq : 3≤q) (hL8 : Real.log 8≤L) (hL2 : Real.log 2≤3*Scales.alpha q*L)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hCap : HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 lambda≤Ccap)
    (hC : 1≤C) (hcsep : 0<c) (hcsepmax : c≤1/2)
    (hδ : 0<δ) (hδmax : δ≤1/64) (hr : 0<r) (hrmax : r≤1/32)
    (hTechnical : HierarchyQuietConcentrationC1.TechnicalData r Ccap eta0 C)
    (hMargins : Scales.ScaleMarginsAt q L)
    (hEtaAll : ∀n:ℕ,0<Scales.eta q L n ∧ Scales.eta q L n<eta0 ∧ Scales.eta q L n<1)
    (hMargin : ∀n:ℕ,4*(Scales.d q L n*r)<δ*Scales.R L n)
    (hSmall : ∀n:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient (2*C) c*
      Scales.SourceErrorSmall.cost q L n<1)
    (hCostSmall : ∀n:ℕ,(1+HierarchySourceMidpointScaleC1.offsetConstant (2*C)+
      HierarchySourceActionIntegralC1.actionConstant (2*C))*Scales.SourceErrorSmall.cost q L n<1/32)
    (hStableSmall : ∀n:ℕ,HierarchySourceStableBoundC1.stableConstant (2*C)*Scales.ReferenceBox.width q L n<1/32)
    (hCoreFactor : ∀n:ℕ,C*(2:ℝ)^(2/5:ℝ)*(Scales.eta q L n)^(1/45:ℝ)<r/2)
    (hMacroAll : ∀n:ℕ,
      ((136+8*HierarchySourceMidpointScaleC1.offsetConstant (2*C))*
        Scales.h L^Scales.beta q*Scales.R L n+
        33792*(2*C)*(Scales.d q L n/Scales.tau q L n)*(Scales.eta q L n)^2≤δ*Scales.R L n/4) ∧
      ((2+r)*Scales.d q L n≤δ*Scales.R L n/2))
    {T : ℝ} (hT : 0<T) (hT1 : T≤1)
    {n N : ℕ} (hnN : n ≤ N)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hpos : ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ k j x)
    (hmass : ∀ k ≤ N, ∀ j, (∫ x : Plane, μ₀ k j x)=1)
    (hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    :
    let Z:=TransportedCanonicalReference.reference T Ω
    ∀ (_hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (_hSame : ∀ t ∈ Ioo (0 : ℝ) T, ∀ k ∈ (Finset.range (N+1)).erase n, ∀ l : Fin 4,
      ∀ᵐ y ∂(volume : Measure Plane), μ k l t y ≠ 0 →
        ∀ j ∈ Finset.univ.erase l, ∀ᵐ z ∂(volume : Measure Plane),
          μ k j t z ≠ 0 → c*Scales.d q L k ≤ ‖y-z‖)
    (_hVariance : ∀ t ∈ Icc (0 : ℝ) T, (∑ j, variance (μ n j t)) ≤ 8*C*(Scales.a q L n)^2)
    (Uinit θinit : ℝ) (_hUinit : |Uinit| ≤ 1/16)
    (_hDisk : ∀ i, μ₀ n i =ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      ((Scales.R L n:Plane)+Scales.d q L n • CenteredGeometry.configuration 1 Uinit 0 θinit 0 i)),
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
    let F:=IntervalContinuousFlow.forward T (fun t=>canonicalVelocity (Ω t))
    ContinuousOn (SourceSupportRadiusContinuity.rawRadius (μ₀ n) F (centers (μ n))) (Icc 0 T) ∧
    ContinuousOn (SourceSupportRadiusContinuity.rawRadius (μ₀ n) F
      (fun _ t=>Z t+(Scales.R L n:Plane))) (Icc 0 T) ∧
    ContinuousOn (fun t=>∑i:Fin 4,variance (μ n i t)) (Icc 0 T) ∧
    (∀t∈Icc (0:ℝ) T,
      SourceSupportRadiusContinuity.rawRadius (μ₀ n) F (centers (μ n)) t≤
        d*(C*SupportScale.polynomialRadius (Scales.eta q L n) (t/τ)) ∧
      SourceSupportRadiusContinuity.rawRadius (μ₀ n) F (centers (μ n)) t<d*(r/2) ∧
      SourceSupportRadiusContinuity.rawRadius (μ₀ n) F (fun _ t=>Z t+(Scales.R L n:Plane)) t≤
        3*δ*Scales.R L n/4 ∧
      SourceSupportRadiusContinuity.rawRadius (μ₀ n) F (fun _ t=>Z t+(Scales.R L n:Plane)) t<δ*Scales.R L n ∧
      (∑i:Fin 4,variance (μ n i t))<8*C*(Scales.a q L n)^2) ∧
    (Integrable (fun v=>(PrescribedExteriorTransport.sourceDefect strength ν Vn
        (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) O v:ℝ))
        ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable (fun v=>|U v|) ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable (fun v=>|V v|) ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      ∀σ∈Icc (0:ℝ) S,(∫v in 0..σ,|U v|)≤σ/16 ∧ (∫v in 0..σ,|V v|)≤σ/16 ∧
        (∫v in 0..σ,(PrescribedExteriorTransport.sourceDefect strength ν Vn
          (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) O v:ℝ))≤
          HierarchySourceDefectBoundC1.shapeConstant*(σ/8+
            HierarchySourceMidpointScaleC1.offsetConstant (2*C)*
              Scales.h L^(2*Scales.beta q-1)*Scales.R L n^(4*Scales.alpha q))+
          256*Scales.h L^Scales.beta q*T+4*(2*C)*(8192+256)*(Scales.eta q L n)^2/τ) ∧
    (∀σ∈Icc (0:ℝ) S,|U σ-Uinit|≤σ*(rateConstant/16+
      HierarchySourceStableBoundC1.stableConstant (2*C)*Scales.ReferenceBox.width q L n)) ∧
    (|Uinit|≤1/64→S*(rateConstant/16+
      HierarchySourceStableBoundC1.stableConstant (2*C)*Scales.ReferenceBox.width q L n)≤1/64→
      ∀σ∈Icc (0:ℝ) S,|U σ|≤1/32) ∧
    AbsolutelyContinuousOnInterval O 0 S ∧
      Integrable (LiteralNormSourceSupport.budget r strength ν Vn O)
        ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      (∀ σ∈Icc (0:ℝ) S,
        BddAbove (SourceRotationBudget.instantaneous r ν Vn O '' Icc (0:ℝ) σ) ∧
        SourceRotationBudget.total σ r strength ν Vn O<Ccap ∧
        ExtendedSourceRotationBudget.total σ r strength ν Vn O<ENNReal.ofReal Ccap) ∧
      Concentration (Scales.eta q L n) r C S ν un ∧
      AbsolutelyContinuousOnInterval A 0 S ∧ AbsolutelyContinuousOnInterval U 0 S ∧
      AbsolutelyContinuousOnInterval V 0 S ∧
      (∀s∈Icc (0:ℝ) S,
        |A s-1|<1/32 ∧ |V s|<1/32 ∧ ‖ξ s‖<1/32 ∧
        C*SupportScale.polynomialRadius (Scales.eta q L n) s<r/2 ∧
        ∀j:Fin 4,∀ᵐx∂(volume:Measure Plane),
          x∉Metric.closedBall (centers ν j s) (r/2)→ν j s x=0) ∧
    ∀t∈Icc (0:ℝ) T,
      ‖SourceMeanCenter.center (μ n) t-Z t-(Scales.R L n:Plane)‖≤δ*Scales.R L n/4 ∧
      (∑ j,variance (μ n j t))≤4*C*(Scales.a q L n)^2 ∧
      ∀j:Fin 4,
        (Integrable (fun x:Plane=>μ n j t x • x) volume ∧
          Integrable (fun y:Plane=>ν j (t/τ) y • y) volume ∧
          centers ν j (t/τ)=d⁻¹ • centers (μ n) j t) ∧
        (∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers (μ n) j t) (d*r)→μ n j t x=0) ∧
        (∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z t+(Scales.R L n:Plane))
          (3*δ*Scales.R L n/4)→μ n j t x=0) ∧
        SourceEssentialSupport.essentialSupport (μ n j t)⊆
          Metric.ball (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n) := by
  dsimp only
  have hCvar:0≤2*C:=by linarith only [hC]
  have hC0:0≤C:=by linarith only [hC]
  let Cχ:=HierarchySourceMidpointScaleC1.offsetConstant (2*C)
  let CA:=HierarchySourceActionIntegralC1.actionConstant (2*C)
  let CV:=HierarchySourceStableBoundC1.stableConstant (2*C)
  have hχ:0≤Cχ:=(sq_nonneg _).trans (le_max_right _ _)
  have hCA:0≤CA:=by dsimp only [CA,HierarchySourceActionIntegralC1.actionConstant];positivity
  have hShape:0<HierarchySourceStableBoundC1.shapeConstant:=
    (Classical.choose_spec HierarchySourceShapeDynamicsC1.exists_bound).1
  have hCV:0≤CV:=by dsimp only [CV,HierarchySourceStableBoundC1.stableConstant];positivity
  let K:=1+Cχ+CA
  have hK:0≤K:=by dsimp only [K];positivity
  have hχK:Cχ≤K:=by dsimp only [K];linarith only [hCA]
  have hCAK:CA≤K:=by dsimp only [K];linarith only [hχ]
  let Z:=TransportedCanonicalReference.reference T Ω
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let S:=T/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hL0:0≤L:=(Scales.L_pos_of_log_eight_le hL8).le
  intro hcarrier hSame hVariance Uinit θinit hUinit hDisk hSupp A U V θ ξ hA hU hV hξ hchart
  have hTopCurrent (t:ℝ) (ht:t∈Icc (0:ℝ) T) (j:Fin 4):MemLp (μ n j t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j) (hTop n hnN j) t ht).1
  have hProps (t:ℝ) (ht:t∈Icc (0:ℝ) T) (j:Fin 4):
      Integrable (μ n j t) volume ∧ (∀ᵐx∂(volume:Measure Plane),0≤μ n j t x) ∧
        (∫x:Plane,μ n j t x)=1:=by
    have hh:=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr n hnN j t ht) (memLp_one_iff_integrable.mp (h1 n hnN j)) (hpos n hnN j)
    exact ⟨hh.1,hh.2.1,hh.2.2.trans (hmass n hnN j)⟩
  have hCenters (t:ℝ) (ht:t∈Icc (0:ℝ) T) (j:Fin 4):centers (μ n) j t∈
      Metric.closedBall (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n):=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall
      (memLp_one_iff_integrable.mpr (hProps t ht j).1) (hTopCurrent t ht j)
      (hProps t ht j).2.1 (hProps t ht j).2.2
      (mul_nonneg hδ.le (Scales.R_pos L n).le) (hcarrier t ht n hnN j)).2.2
  have hRadius (t:ℝ) (ht:t∈Icc (0:ℝ) T):∀j,
      ‖centers (μ n) j t-Vortex.centroid (centers (μ n) 0 t) (centers (μ n) 1 t)
        (centers (μ n) 2 t) (centers (μ n) 3 t)‖≤2*d:=by
    let s:=t/τ
    have hs:s∈Icc (0:ℝ) S:=
      ⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
    have hTime:time 0 τ s=t:=by dsimp only [time,s];field_simp;ring
    have hChartCurrent:CenteredChart.axesCLM
        (fun j=>center (CanonicalSpatialRescaling.density d 1 (μ n j t)))=
          FullChartSmooth.inverseTuple ((A s,U s,V s),(θ s,ξ s)):=by
      have hh:=hchart s hs
      change CenteredChart.axesCLM
        (fun j=>center (CanonicalSpatialRescaling.density d 1 (μ n j (time 0 τ s))))=_ at hh
      simpa only [hTime] using hh
    exact (SourceChartPhysicalRadiusC1.bound_at hd (fun j=>μ n j t) (hTopCurrent t ht)
      (fun _=>Z t+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n)
      (fun j=>hcarrier t ht n hnN j) (hA s hs) (hU s hs) (hV s hs) (hξ s hs) hChartCurrent).2
  have hRef:=TransportedCanonicalReference.bounds (q:=(3:ℝ))
    (M:=(eLpNorm Ω₀ 1 volume).toReal+(eLpNorm Ω₀ (ENNReal.ofReal 3) volume).toReal)
    hT (by norm_num) hflow hΩtr hΩ1 hΩTop le_rfl
  have hVar:∀t∈Icc (0:ℝ) T,(∑j,variance (μ n j t))≤4*(2*C)*(Scales.a q L n)^2:=by
    intro t ht
    convert hVariance t ht using 1;ring
  have hCon:=concentration_at hq hL8 hL2 hCfr hCap hC hcsep hcsepmax hδ hδmax hr hrmax
    hTechnical hMargins hEtaAll hMargin hSmall hT hT1 hnN hflow hΩtr hΩ1 hΩTop
    μ μ₀ htr hInit h1 hTop hpos hmass hc hμ Z hRef.2.2.1 hRef.1.contDiffOn
    hcarrier hCenters hSame hRadius hVariance (Scales.R L n:Plane) Uinit θinit hUinit hDisk
    hSupp A U V θ ξ hA hU hV hξ hchart
  have hMacro:=HierarchyQuietMacroCarrierFromChartC1.bound hT hT1 hq hL8 hL2 hδ hδmax hCvar hr
    (by linarith only [hrmax] : r≤1/16) hnN (hMargin n) (hMacroAll n).1 (hMacroAll n).2
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ hcarrier hVar
    1 Uinit 0 θinit hDisk hSupp
    (fun v hv=>⟨A v,U v,V v,θ v,ξ v,hA v hv,hU v hv,hV v hv,hξ v hv,hchart v hv⟩)
  have hShapeData:=HierarchySourceStableBoundC1.bound
    hT hT1 hq hL8 hL2 hδ hδmax hCvar hr (by linarith only [hrmax] : r≤1/16) hnN (hMargin n)
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ Z hRef.1.continuous.continuousOn
    hcarrier hCenters hRadius hVar (Scales.R L n:Plane) Uinit θinit hUinit hDisk
    hSupp A U V θ ξ hA hU hV hξ hchart
  have hUInitial:=hShapeData.1
  have hResidual:=hShapeData.2.2.2.2.2.2.1
  obtain ⟨_,_,hAAC,hUAC,hVAC,_,_,hStable,_,_⟩:=hShapeData
  have hClockDefect:=defect_prefix hT hT1 hq hL8 hL2 hδ hδmax hCvar hr
    (hrmax.trans (by norm_num : (1/32:ℝ)≤1/16)) hnN (hMargin n)
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    Z hRef.1.continuous.continuousOn hcarrier hCenters hRadius hVar
    (Scales.R L n:Plane) Uinit θinit hUinit hDisk hSupp A U V θ ξ hA hU hV hξ hchart
  have hIncrement:∀σ∈Icc (0:ℝ) S,|U σ-Uinit|≤σ*(rateConstant/16+
      CV*Scales.ReferenceBox.width q L n):=by
    have hRate:∀s∈Ioo (0:ℝ) S,|deriv U s|≤rateConstant/16+CV*Scales.ReferenceBox.width q L n:=by
      intro s hs
      have he:=(hResidual s hs)
      have hr:|deriv U s-coordinateRate (A s,U s,V s)*U s|≤CV*Scales.ReferenceBox.width q L n:=by
        dsimp only [CV,Scales.ReferenceBox.width]
        linarith only [he,abs_nonneg (deriv A s),
          abs_nonneg (deriv V s+coordinateRate (A s,U s,V s)*V s)]
      have hp:=mul_le_mul (rateConstant_spec.2 (A s) (U s) (V s)
        (hA s (Ioo_subset_Icc_self hs)) (hU s (Ioo_subset_Icc_self hs))
        (hV s (Ioo_subset_Icc_self hs))) (hU s (Ioo_subset_Icc_self hs))
        (abs_nonneg _) (zero_le_one.trans rateConstant_spec.1)
      have ht:=abs_add_le (deriv U s-coordinateRate (A s,U s,V s)*U s)
        (coordinateRate (A s,U s,V s)*U s)
      rw [sub_add_cancel,abs_mul] at ht
      linarith only [ht,hr,hp]
    simpa only [hUInitial] using ac_increment_bound (div_nonneg hT.le hτ.le) hUAC hRate
  have hUSmall:|Uinit|≤1/64→S*(rateConstant/16+CV*Scales.ReferenceBox.width q L n)≤1/64→
      ∀σ∈Icc (0:ℝ) S,|U σ|≤1/32:=by
    intro hi hc σ hσ
    have hW:0≤Scales.ReferenceBox.width q L n:=by
      dsimp only [Scales.ReferenceBox.width]
      exact add_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg (Scales.h_pos L).le _)) (sq_nonneg _)
    have hK:0≤rateConstant/16+CV*Scales.ReferenceBox.width q L n:=by
      have hM:=zero_le_one.trans rateConstant_spec.1
      positivity
    have hb:=(hIncrement σ hσ).trans (mul_le_mul_of_nonneg_right hσ.2 hK)
    have ht:=abs_add_le (U σ-Uinit) Uinit
    rw [sub_add_cancel] at ht
    linarith only [hb,ht,hi,hc]
  have hAction:=HierarchySourceActionIntegralC1.bound hT hT1 hq hL8 hL2 hδ hδmax hCvar hr
    (by linarith only [hrmax] : r≤1/16) hnN (hMargin n)
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ Z hRef.1.continuous.continuousOn
    hcarrier hCenters hRadius hVar (Scales.R L n:Plane) Uinit 0 θinit hDisk hSupp
    (fun s hs=>⟨A s,U s,V s,θ s,ξ s,hA s hs,hU s hs,hV s hs,hξ s hs,hchart s hs⟩)
  have hMid:=HierarchySourceMidpointScaleC1.bound hT hT1 hq hL8 hL2 hδ hδmax hCvar hnN
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass (hc n hnN) (hμ n hnN)
    Z hcarrier hCenters hRadius hVar (Scales.R L n:Plane) 1 Uinit 0 θinit hDisk
  let η:=Scales.eta q L n
  have hPhysicalVariance (t:ℝ) (ht:t∈Icc (0:ℝ) T):
      (∑j,variance (μ n j t))≤4*C*(Scales.a q L n)^2:=by
    let s:=t/τ
    have hs:s∈Icc (0:ℝ) S:=
      ⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
    have hTime:time 0 τ s=t:=by dsimp only [time,s];field_simp;ring
    have hOne (j:Fin 4):variance (μ n j t)≤C*(Scales.a q L n)^2:=by
      have hh:=hCon.2.2.2.1 s hs j
      have hVN:variance (ν j s)≤C*η^2:=by linarith only [hh.2.1,hh.2.2.1]
      have hm:=SourceProbabilityMoments.variance_and_twentyFourth hd (hTopCurrent t ht j)
        (hcarrier t ht n hnN j) (hProps t ht j).2.1
      have hScaleVar:variance (ν j s)=(d⁻¹)^2*variance (μ n j t):=by
        change variance (CanonicalSpatialRescaling.density d 1 (μ n j (time 0 τ s)))=_
        rw [hTime]
        exact hm.2.2.1
      have hPhysical:variance (μ n j t)=d^2*variance (ν j s):=by
        rw [hScaleVar,←mul_assoc,←mul_pow,mul_inv_cancel₀ hd.ne',one_pow,one_mul]
      calc
        variance (μ n j t)=d^2*variance (ν j s):=hPhysical
        _≤d^2*(C*η^2):=mul_le_mul_of_nonneg_left hVN (sq_nonneg d)
        _=C*(Scales.a q L n)^2:=by dsimp only [d,η,Scales.a];ring
    have hh:=Finset.sum_le_sum (fun j (_:j∈(Finset.univ:Finset (Fin 4)))=>hOne j)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←mul_assoc] using hh
  have hReg:=CanonicalQuietStopMonitorsC1.properties hT hd hflow hΩtr hΩ1 hΩTop
    (μ n) (μ₀ n) (htr n hnN) (h1 n hnN) (hTop n hnN) (hpos n hnN) (hmass n hnN)
    (hc n hnN) (hμ n hnN) (Scales.R L n:Plane)
  have hRaw:∀t∈Icc (0:ℝ) T,
      SourceSupportRadiusContinuity.rawRadius (μ₀ n)
        (IntervalContinuousFlow.forward T (fun t=>canonicalVelocity (Ω t))) (centers (μ n)) t≤
          d*(C*SupportScale.polynomialRadius (Scales.eta q L n) (t/τ)) ∧
      SourceSupportRadiusContinuity.rawRadius (μ₀ n)
        (IntervalContinuousFlow.forward T (fun t=>canonicalVelocity (Ω t))) (centers (μ n)) t<d*(r/2) ∧
      SourceSupportRadiusContinuity.rawRadius (μ₀ n)
        (IntervalContinuousFlow.forward T (fun t=>canonicalVelocity (Ω t)))
        (fun _ t=>Z t+(Scales.R L n:Plane)) t≤3*δ*Scales.R L n/4 ∧
      SourceSupportRadiusContinuity.rawRadius (μ₀ n)
        (IntervalContinuousFlow.forward T (fun t=>canonicalVelocity (Ω t)))
        (fun _ t=>Z t+(Scales.R L n:Plane)) t<δ*Scales.R L n ∧
      (∑i:Fin 4,variance (μ n i t))<8*C*(Scales.a q L n)^2:=by
    intro t ht
    let v:=t/τ
    let rad:=C*SupportScale.polynomialRadius η v
    have hv:v∈Icc (0:ℝ) S:=⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
    have hClock:time 0 τ v=t:=by simp only [time,v,zero_add,mul_div_cancel₀ _ hτ.ne']
    have hRad0:0≤rad:=by
      dsimp only [rad,SupportScale.polynomialRadius]
      exact mul_nonneg hC0 (mul_nonneg (Real.rpow_nonneg (hEtaAll n).1.le _)
        (Real.rpow_nonneg (by linarith only [hv.1] : (0:ℝ)≤1+v) _))
    have hPoly:C*SupportScale.polynomialRadius η v≤C*(2:ℝ)^(2/5:ℝ)*η^(1/45:ℝ):=by
      simpa only [mul_assoc] using (hCon.2.2.2.1 v hv 0).2.2.2.2.2.2.2.1
    have hHalf:rad<r/2:=hPoly.trans_lt (hCoreFactor n)
    have hMacroCarrier (i:Fin 4):∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (Z t+(Scales.R L n:Plane)) (3*δ*Scales.R L n/4)→μ n i t x=0:=
      ((hMacro t ht).2 i).2.2.1
    have hCarrier (i:Fin 4):∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (centers (μ n) i t) (d*rad)→μ n i t x=0:=by
      apply (SourceCenteredCarrierScalingC1.properties (r:=rad) hd (hTopCurrent t ht i) (hMacroCarrier i)).2.2.2.mpr
      have hh:=(hCon.2.2.2.1 v hv i).2.2.2.2.2.2.1
      change ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
        (center (CanonicalSpatialRescaling.density d 1 (μ n i (time 0 τ v)))) rad→
        CanonicalSpatialRescaling.density d 1 (μ n i (time 0 τ v)) x=0 at hh
      simpa only [hClock] using hh
    have hCore:=(hReg.2.2.2.2.1 t ht (d*rad) (mul_nonneg hd.le hRad0)).mpr hCarrier
    have hMR0:0≤3*δ*Scales.R L n/4:=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ.le) (Scales.R_pos L n).le) (by norm_num)
    have hMR:=(hReg.2.2.2.2.2.1 t ht (3*δ*Scales.R L n/4) hMR0).mpr hMacroCarrier
    have hPositive:0<C*(Scales.a q L n)^2:=mul_pos (zero_lt_one.trans_le hC) (sq_pos_of_pos (Scales.a_pos q L n))
    refine ⟨hCore,hCore.trans_lt (mul_lt_mul_of_pos_left hHalf hd),hMR,?_,?_⟩
    · have hh:=mul_pos hδ (Scales.R_pos L n)
      linarith only [hMR,hh]
    · linarith only [hPhysicalVariance t ht,hPositive]
  have hFirst0:0≤Scales.h L^Scales.beta q:=(Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hVar0:0≤(Scales.eta q L n)^2/τ:=div_nonneg (sq_nonneg _) hτ.le
  have hRem0:0≤Scales.h L^(2*Scales.beta q-1)*Scales.R L n^(4*Scales.alpha q):=
    mul_nonneg (Real.rpow_nonneg (Scales.h_pos L).le _) (Real.rpow_nonneg (Scales.R_pos L n).le _)
  have hCost0:0≤Scales.SourceErrorSmall.cost q L n:=add_nonneg (add_nonneg hFirst0 hVar0) hRem0
  have hFirst:Scales.h L^Scales.beta q≤Scales.SourceErrorSmall.cost q L n:=by
    dsimp only [Scales.SourceErrorSmall.cost]
    linarith only [hVar0,hRem0]
  have hPair:Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ≤Scales.SourceErrorSmall.cost q L n:=by
    dsimp only [Scales.SourceErrorSmall.cost,τ]
    linarith only [hRem0]
  refine ⟨hReg.2.2.1,hReg.2.2.2.1,hReg.2.2.2.2.2.2.2.1,hRaw,?_,hIncrement,hUSmall,hCon.1,hCon.2.1,hCon.2.2.1,hCon.2.2.2,hAAC,hUAC,hVAC,?_,?_⟩
  · exact hClockDefect
  · intro s hs
    have ht:time 0 τ s∈Icc (0:ℝ) T:=by
      constructor
      · simpa only [time,zero_add] using mul_nonneg hτ.le hs.1
      · have hh:τ*s≤T:=by simpa only [mul_comm] using (le_div_iff₀ hτ).mp hs.2
        simpa only [time,zero_add] using hh
    have hRot:=SourceNormalizedRotationBound.at_time hd hτ hflow (htr n hnN) (hTop n hnN) ht
      (fun _=>Z (time 0 τ s)+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n)
      (hcarrier _ ht n hnN) (A s) (U s) (V s) (θ s) (ξ s) (hA s hs) (hU s hs) (hV s hs) (hchart s hs)
    have hAActual:|A s-1|<1/32:=by
      rw [←hRot.1]
      have hb:0≤CA*(Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ):=
        mul_nonneg hCA (add_nonneg hFirst0 hVar0)
      calc
        _≤CA*(Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*(time 0 τ s):=
          (hAction.2.2.2.2 _ ht).2
        _≤CA*(Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ):=
          (mul_le_mul_of_nonneg_left (ht.2.trans hT1) hb).trans_eq (mul_one _)
        _≤CA*Scales.SourceErrorSmall.cost q L n:=mul_le_mul_of_nonneg_left hPair hCA
        _≤K*Scales.SourceErrorSmall.cost q L n:=mul_le_mul_of_nonneg_right hCAK hCost0
        _<1/32:=hCostSmall n
    have hVActual:|V s|<1/32:=(hStable s hs).trans_lt (hStableSmall n)
    have hOffset:=SourceNormalizedMidpointC1.at_time hd hflow (htr n hnN) (hTop n hnN) ht
      (fun _=>Z (time 0 τ s)+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n) (hcarrier _ ht n hnN)
    have hXi:ξ s=(CenteredChart.axesCLM (fun j=>centers ν j s)).2:=
      (congrArg Prod.snd (hchart s hs)).symm
    have hXiActual:‖ξ s‖<1/32:=by
      rw [hXi,hOffset.2.2.2.1]
      calc
        _≤Cχ*Scales.h L^(Scales.beta q+1)*Scales.R L n^(5*Scales.alpha q):=(hMid _ ht).2.1
        _≤Cχ*Scales.h L^Scales.beta q:=by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (Scales.ExteriorClockCosts.h_power_radius_le (q:=q) hL0
            (by norm_num : (0:ℝ)≤1) (mul_nonneg (by norm_num : (0:ℝ)≤5) (Scales.alpha_pos hq).le) n) hχ
        _≤Cχ*Scales.SourceErrorSmall.cost q L n:=mul_le_mul_of_nonneg_left hFirst hχ
        _≤K*Scales.SourceErrorSmall.cost q L n:=mul_le_mul_of_nonneg_right hχK hCost0
        _<1/32:=hCostSmall n
    have hPoly:C*SupportScale.polynomialRadius (Scales.eta q L n) s≤
        C*(2:ℝ)^(2/5:ℝ)*(Scales.eta q L n)^(1/45:ℝ):=by
      simpa only [mul_assoc] using (hCon.2.2.2.1 s hs 0).2.2.2.2.2.2.2.1
    have hCore:C*SupportScale.polynomialRadius (Scales.eta q L n) s<r/2:=
      hPoly.trans_lt (hCoreFactor n)
    refine ⟨hAActual,hVActual,hXiActual,hCore,?_⟩
    intro j
    filter_upwards [(hCon.2.2.2.1 s hs j).2.2.2.2.2.2.1] with x hx
    intro hout
    apply hx
    intro hin
    exact hout (Metric.closedBall_subset_closedBall hCore.le hin)
  · intro t ht
    exact ⟨(hMacro t ht).1,hPhysicalVariance t ht,(hMacro t ht).2⟩

/-- Pure scalar margins, after the SAME C but before every index/history/cutoff. -/
def NumericalData (q L C c B δ r:ℝ):Prop:=
  (∀n:ℕ,
    HierarchySourceBudgetSmallC1.remainderCoefficient (2*C) c*Scales.SourceErrorSmall.cost q L n<1 ∧
    (1+HierarchySourceMidpointScaleC1.offsetConstant (2*C)+HierarchySourceActionIntegralC1.actionConstant (2*C))*
      Scales.SourceErrorSmall.cost q L n<1/32 ∧
    HierarchySourceStableBoundC1.stableConstant (2*C)*Scales.ReferenceBox.width q L n<1/32 ∧
    C*(2:ℝ)^(2/5:ℝ)*(Scales.eta q L n)^(1/45:ℝ)<r/2 ∧
    B*Scales.ReferenceBox.width q L n<1/64 ∧
    ((136+8*HierarchySourceMidpointScaleC1.offsetConstant (2*C))*Scales.h L^Scales.beta q*Scales.R L n+
      33792*(2*C)*(Scales.d q L n/Scales.tau q L n)*(Scales.eta q L n)^2≤δ*Scales.R L n/4) ∧
    ((2+r)*Scales.d q L n≤δ*Scales.R L n/2))

/-- The original inclusive future schedule pays the lower native clock and
all scalar geometric margins at ONE threshold, before all finite cutoffs. -/
theorem eventually_numerical {q C c B δ r Csched:ℝ} (hq:3≤q) (hC:1≤C)
    (hc:0<c) (hB:0≤B) (hδ:0<δ) (hr:0<r) (hrmax:r≤1/32) (hCs:0≤Csched):
    ∀ᶠL:ℝ in atTop,NumericalData q L C c B δ r ∧
      ∀k n N:ℕ,k<n→∀T:ℝ,0≤T→
        T≤Csched*(∑j∈Finset.Icc n N,Scales.tau q L j*(1+Scales.ell q L j))→
        T/Scales.tau q L k<1 ∧
        (T/Scales.tau q L k)*(rateConstant/16+
          HierarchySourceStableBoundC1.stableConstant (2*C)*Scales.ReferenceBox.width q L k)<1/64:=by
  let CV:=HierarchySourceStableBoundC1.stableConstant (2*C)
  let K:=1+HierarchySourceMidpointScaleC1.offsetConstant (2*C)+HierarchySourceActionIntegralC1.actionConstant (2*C)
  have hCvar:0≤2*C:=by linarith only [hC]
  have hChi:0≤HierarchySourceMidpointScaleC1.offsetConstant (2*C):=
    (sq_nonneg _).trans (le_max_right _ _)
  have hCA:0≤HierarchySourceActionIntegralC1.actionConstant (2*C):=by
    dsimp only [HierarchySourceActionIntegralC1.actionConstant];positivity
  have hK:0≤K:=by dsimp only [K];positivity
  have hShape:0<HierarchySourceStableBoundC1.shapeConstant:=
    (Classical.choose_spec HierarchySourceShapeDynamicsC1.exists_bound).1
  have hCV:0≤CV:=by dsimp only [CV,HierarchySourceStableBoundC1.stableConstant];positivity
  have hRem:=HierarchySourceBudgetSmallC1.remainderCoefficient_nonneg hCvar hc
  obtain ⟨cut,hcut,hSmall⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((SupportScale.tendsto_smallPower_zero C).eventually_lt_const (half_pos hr))
  obtain ⟨LE,_hLE,_hLE0,hEta⟩:=Scales.SourceEtaSmall.exists_threshold hq hcut 0
  obtain ⟨LM,_hLM,_hLM0,hMacro⟩:=HierarchyQuietMacroParameters.exists_threshold
    hq hCvar hδ hr (hrmax.trans (by norm_num : (1/32:ℝ)≤1/16)) 0
  let D:=rateConstant/16+1
  have hM:0≤rateConstant:=zero_le_one.trans rateConstant_spec.1
  have hD:0<D:=by dsimp only [D];positivity
  have hTol:0<(1:ℝ)/(64*D):=by positivity
  filter_upwards [Scales.SourceErrorSmall.eventually_all_small hq hRem zero_lt_one,
    Scales.SourceErrorSmall.eventually_all_small hq hK (by norm_num : (0:ℝ)<1/32),
    Scales.ReferenceBox.eventually_all_small hq hCV (by norm_num : (0:ℝ)<1/32),
    Scales.ReferenceBox.eventually_all_small hq hB (by norm_num : (0:ℝ)<1/64),
    eventually_ge_atTop LE,eventually_ge_atTop LM,
    Scales.SourceComparisonShortClock.eventually_finite_schedule hq hCs zero_lt_one,
    Scales.SourceComparisonShortClock.eventually_finite_schedule hq hCs hTol]
    with L hRemL hKL hVL hBL hEL hML hClockOne hClockSmall
  refine ⟨?_,?_⟩
  · intro n
    have hCore:=hSmall ⟨(hEta L hEL n).1,(hEta L hEL n).2.1⟩
    have hMac:=(hMacro L hML).2.2 n
    exact ⟨hRemL.2 n,hKL.2 n,hVL.2 n,hCore,hBL.2 n,hMac.1,hMac.2.1⟩
  · intro k n N hkn T hT hSchedule
    have hs:0≤T/Scales.tau q L k:=div_nonneg hT (Scales.tau_pos q L k).le
    have hShort:=hClockSmall.2.2 k n N hkn T hT hSchedule
    have hCoeff:rateConstant/16+CV*Scales.ReferenceBox.width q L k≤D:=by
      dsimp only [D]
      linarith only [hVL.2 k]
    refine ⟨hClockOne.2.2 k n N hkn T hT hSchedule,?_⟩
    calc
      _≤(T/Scales.tau q L k)*D:=mul_le_mul_of_nonneg_left hCoeff hs
      _<(1/(64*D))*D:=mul_lt_mul_of_pos_right hShort hD
      _=1/64:=by field_simp

end EulerLean.Patch.OriginalShortClockGeometry
