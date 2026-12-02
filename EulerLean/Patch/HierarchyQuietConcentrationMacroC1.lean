import EulerLean.Patch.HierarchyQuietConcentrationC1
import EulerLean.Patch.HierarchyQuietMacroParameters
import EulerLean.Patch.HierarchyQuietMacroCarrierFromChartC1

/-!
# Joint quiet concentration, variance and macro improvement on one safe prefix

Source PDF pp.33--35. Technical eta0/Crot are fixed FIRST at a numeric allowance above the quiet baseline;
the same generic TechnicalData is retained BEFORE the
provisional Cvar=2*Crot and derived reference width BRef. Only afterward
the uniform macro threshold is fed into the prior quiet threshold, giving
ONE original L before every index, cutoff, flow, phase and safe prefix.

The same actual canonical reference derives its own AC/C1. Original
transport derives current probability data; the honest macro carrier and
actual normalized chart derive centroid localization and physical2d
radius before technical concentration. The same concentration and macro
consumers then improve physical variance and the actual macro carrier.
Honest macro/core/chart/variance and remote pair-gap stops remain inputs.
The actual quiet budget still fits its original smaller allowance, and the
old public theorem is an exact quiet-allowance specialization. No quiet
shooting selection, simultaneous nonexit or new PDE is claimed.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietConcentrationMacroC1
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
  obtain ⟨η₀,hη₀,hη01,C,hC,hTechnical,hQuiet⟩:=HierarchyQuietConcentrationC1.exists_constants_with_allowance
    hq hCfr hCap c ε δ r hcsep hcsepmax hε hδ hδmax hr hrmax degrees
  have hCvar:0≤2*C:=by linarith only [hC]
  refine ⟨η₀,hη₀,hη01,C,hC,hTechnical,?_⟩
  intro L₀
  obtain ⟨LM,hLM,_,hMacroAt⟩:=HierarchyQuietMacroParameters.exists_threshold
    hq hCvar hδ hr (by linarith only [hrmax] : r≤1/16) L₀
  obtain ⟨L,hLower,hL8,hL2,hEta,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hActual⟩:=hQuiet LM
  have hMacroAll (n:ℕ):=(hMacroAt L hLower).2.2 n
  refine ⟨L,hLM.trans hLower,hL8,hL2,hEta,hMargin,hMargins,hVarianceMargin,hDistance,
    hTimeMargin,hBox,hStatic,(fun n=>⟨(hMacroAll n).1,(hMacroAll n).2.1⟩),?_⟩
  intro T hT hT1 n N hnN Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
  let Z:=TransportedCanonicalReference.reference T Ω
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let S:=T/τ
  let η:=Scales.eta q L n
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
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
  have hConcentration:=hActual hT hT1 hnN hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    Z hRef.2.2.1 hRef.1.contDiffOn hcarrier hCenters hSame hRadius hVariance
    (Scales.R L n:Plane) Uinit θinit hUinit hDisk hSupp A U V θ ξ hA hUbox hV hξ hchart
  have hVar:∀t∈Icc (0:ℝ) T,(∑j,variance (μ n j t))≤4*(2*C)*(Scales.a q L n)^2:=by
    intro t ht
    convert hVariance t ht using 1; ring
  have hMacro:=HierarchyQuietMacroCarrierFromChartC1.bound hT hT1 hq hL8 hL2 hδ hδmax hCvar hr
    (by linarith only [hrmax] : r≤1/16) hnN (hMargin n) (hMacroAll n).1 (hMacroAll n).2.1
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ hcarrier hVar
    1 Uinit 0 θinit hDisk hSupp
    (fun s hs=>⟨A s,U s,V s,θ s,ξ s,hA s hs,hU s hs,hV s hs,hξ s hs,hchart s hs⟩)
  have hPhysicalVariance (t:ℝ) (ht:t∈Icc (0:ℝ) T):
      (∑j,variance (μ n j t))≤4*C*(Scales.a q L n)^2:=by
    let s:=t/τ
    have hs:s∈Icc (0:ℝ) S:=
      ⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
    have hTime:time 0 τ s=t:=by dsimp only [time,s];field_simp;ring
    have hOne (j:Fin 4):variance (μ n j t)≤C*(Scales.a q L n)^2:=by
      have hh:=hConcentration.2.2.2.1 s hs j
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
  refine ⟨hConcentration.1,hConcentration.2.1,hConcentration.2.2.1,hConcentration.2.2.2,?_⟩
  intro t ht
  exact ⟨(hMacro t ht).1,hPhysicalVariance t ht,(hMacro t ht).2⟩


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

end EulerLean.Patch.HierarchyQuietConcentrationMacroC1
