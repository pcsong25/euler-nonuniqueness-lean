import EulerLean.Patch.HierarchyQuietConcentrationMacroC1
import EulerLean.Patch.SourceNormalizedRotationBound
import EulerLean.Scales.SourceErrorSmall

/-!
# Strict quiet improvements of the other chart and core guards

Source PDF pp.33--35. The genuine quiet concentration constant is selected at a fixed numeric
allowance above the quiet baseline, and its entire generic TechnicalData
is retained globally
BEFORE provisional variance/reference width and ONE late L. Existing
actual action/stable/midpoint estimates and true moment identities improve
A,V,xi and the core carrier on the SAME honest safe prefix. Quiet U faces
remain intentional exits. The old theorem is an exact quiet-allowance
specialization with its original stronger quiet budget. No supplied improved monitor, jet, phase
regularity, simultaneous nonexit or quiet shooting selection is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietOtherStopsC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1 MaterialStreamHessian
open HierarchySourceConcentrationC1
open scoped ENNReal Topology

theorem exists_constants_with_allowance {q Cfr Ccap : ℝ} (hq : 3≤q)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hCap:HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda≤Ccap)
    (c ε δ r : ℝ) (hcsep : 0<c) (hcsepmax : c≤1/2)
    (hε : 0<ε) (hδ : 0<δ) (hδmax : δ≤1/64)
    (hr : 0<r) (hrmax : r≤1/32) (degrees : Finset ℕ) :
    let C0:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda
    ∃ η₀>0,η₀<1 ∧ ∃ C≥1,
    HierarchyQuietConcentrationC1.TechnicalData r Ccap η₀ C ∧
    let Cvar:=2*C
    let BRef:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∀ L₀ : ℝ, ∃ L:ℝ,L₀≤L ∧ Real.log 8≤L ∧ Real.log 2≤3*Scales.alpha q*L ∧
      (∀ n:ℕ,0<Scales.eta q L n ∧ Scales.eta q L n<η₀ ∧ Scales.eta q L n<1) ∧
      (∀ n:ℕ,4*(Scales.d q L n*r)<δ*Scales.R L n) ∧ Scales.ScaleMarginsAt q L ∧
      (∀ m∈degrees,Scales.varianceMarginSup q L m<ε) ∧ Scales.distanceMarginSup q L<ε ∧
      (∑' n:ℕ,Scales.tau q L n*(1+Scales.ell q L n))<ε ∧
      (∀ n:ℕ,BRef*Scales.ReferenceBox.width q L n<1/16) ∧
      (∀ n:ℕ,Scales.a q L n+2*Scales.d q L n≤δ*Scales.R L n/2) ∧
      (∀ n:ℕ,
        ((136+8*HierarchySourceMidpointScaleC1.offsetConstant Cvar)*
          Scales.h L^Scales.beta q*Scales.R L n+
          33792*Cvar*(Scales.d q L n/Scales.tau q L n)*(Scales.eta q L n)^2≤
            δ*Scales.R L n/4) ∧
        ((2+r)*Scales.d q L n≤δ*Scales.R L n/2)) ∧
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
    ,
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
  obtain ⟨η₀,hη₀,hη01,C,hC,hTechnical,hJoint⟩:=HierarchyQuietConcentrationMacroC1.exists_constants_with_allowance
    hq hCfr hCap c ε δ r hcsep hcsepmax hε hδ hδmax hr hrmax degrees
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
  obtain ⟨ηcore,hηcore,_,hCoreSmall⟩:=SupportScale.exists_threshold hC0 (show 0<r/2 by linarith only [hr])
  refine ⟨η₀,hη₀,hη01,C,hC,hTechnical,?_⟩
  intro L₀
  obtain ⟨LA,hLA⟩:=eventually_atTop.mp
    (Scales.SourceErrorSmall.eventually_all_small hq hK (show (0:ℝ)<1/32 by norm_num))
  obtain ⟨LV,hLV⟩:=eventually_atTop.mp
    (Scales.ReferenceBox.eventually_all_small hq hCV (show (0:ℝ)<1/32 by norm_num))
  obtain ⟨Lη,hLη,_,hEtaCore⟩:=Scales.SourceEtaSmall.exists_threshold hq hηcore (max L₀ (max LA LV))
  obtain ⟨L,hLower,hL8,hL2,hEta,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,hActual⟩:=hJoint Lη
  have hBase:max L₀ (max LA LV)≤L:=hLη.trans hLower
  have hLA':LA≤L:=(le_max_left _ _).trans ((le_max_right _ _).trans hBase)
  have hLV':LV≤L:=(le_max_right _ _).trans ((le_max_right _ _).trans hBase)
  have hCostSmall:= (hLA L hLA').2
  have hStableSmall:= (hLV L hLV').2
  have hηcoreAll:=hEtaCore L hLower
  refine ⟨L,(le_max_left _ _).trans hBase,hL8,hL2,hEta,hMargin,hMargins,hVarianceMargin,hDistance,
    hTimeMargin,hBox,hStatic,hMacroAll,?_⟩
  intro T hT hT1 n N hnN Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
  let Z:=TransportedCanonicalReference.reference T Ω
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let S:=T/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hL0:0≤L:=(Scales.L_pos_of_log_eight_le hL8).le
  intro hcarrier hSame hVariance Uinit θinit hUinit hDisk hSupp A U V θ ξ hA hUbox hV hξ hchart
  have hU (s:ℝ) (hs:s∈Icc (0:ℝ) S):|U s|≤1/16:=
    (hUbox s hs).trans (hBox n).le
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
  have hResult:=hActual hT hT1 hnN hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    hcarrier hSame hVariance Uinit θinit hUinit hDisk hSupp A U V θ ξ hA hUbox hV hξ hchart
  obtain ⟨_,_,hAAC,hUAC,hVAC,_,_,hStable,_,_⟩:=HierarchySourceStableBoundC1.bound
    hT hT1 hq hL8 hL2 hδ hδmax hCvar hr (by linarith only [hrmax] : r≤1/16) hnN (hMargin n)
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ Z hRef.1.continuous.continuousOn
    hcarrier hCenters hRadius hVar (Scales.R L n:Plane) Uinit θinit hUinit hDisk
    hSupp A U V θ ξ hA hU hV hξ hchart
  have hAction:=HierarchySourceActionIntegralC1.bound hT hT1 hq hL8 hL2 hδ hδmax hCvar hr
    (by linarith only [hrmax] : r≤1/16) hnN (hMargin n)
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ Z hRef.1.continuous.continuousOn
    hcarrier hCenters hRadius hVar (Scales.R L n:Plane) Uinit 0 θinit hDisk hSupp
    (fun s hs=>⟨A s,U s,V s,θ s,ξ s,hA s hs,hU s hs,hV s hs,hξ s hs,hchart s hs⟩)
  have hMid:=HierarchySourceMidpointScaleC1.bound hT hT1 hq hL8 hL2 hδ hδmax hCvar hnN
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass (hc n hnN) (hμ n hnN)
    Z hcarrier hCenters hRadius hVar (Scales.R L n:Plane) 1 Uinit 0 θinit hDisk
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
  refine ⟨hResult.1,hResult.2.1,hResult.2.2.1,hResult.2.2.2.1,hAAC,hUAC,hVAC,?_,hResult.2.2.2.2⟩
  intro s hs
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
  have hDuration:s≤(Scales.eta q L n)^(-1/2:ℝ):=
    hs.2.trans ((div_le_div_of_nonneg_right hT1 hτ.le).trans (hMargins.physicalTimeInSupportInterval n))
  have hCore:C*SupportScale.polynomialRadius (Scales.eta q L n) s<r/2:=
    hCoreSmall _ (hηcoreAll n).1 (hηcoreAll n).2.1 s hs.1 hDuration
  refine ⟨hAActual,hVActual,hXiActual,hCore,?_⟩
  intro j
  filter_upwards [(hResult.2.2.2.1.1 s hs j).2.2.2.2.2.2.1] with x hx
  intro hout
  apply hx
  intro hin
  exact hout (Metric.closedBall_subset_closedBall hCore.le hin)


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
      (∀ n:ℕ,
        ((136+8*HierarchySourceMidpointScaleC1.offsetConstant Cvar)*
          Scales.h L^Scales.beta q*Scales.R L n+
          33792*Cvar*(Scales.d q L n/Scales.tau q L n)*(Scales.eta q L n)^2≤
            δ*Scales.R L n/4) ∧
        ((2+r)*Scales.d q L n≤δ*Scales.R L n/2)) ∧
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
    ,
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
  obtain ⟨η0,hη0,hη01,C,hC,_hTechnical,hAll⟩:=exists_constants_with_allowance
    hq hCfr (le_refl _) c ε δ r hcsep hcsepmax hε hδ hδmax hr hrmax degrees
  exact ⟨η0,hη0,hη01,C,hC,hAll⟩

end EulerLean.Patch.HierarchyQuietOtherStopsC1
