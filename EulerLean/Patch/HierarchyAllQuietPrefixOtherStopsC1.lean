import EulerLean.Patch.HierarchyAllQuietOtherStopsC1
import EulerLean.Patch.TransportedCanonicalReferenceRestrictionC1
import EulerLean.Euler.IntervalFlowRestriction

/-!
# All-quiet improvements on prefixes of the SAME whole history

Source PDF28--35. Numeric Ccap and c select SAME technical concentration constants; their
generic technical result is retained before Cvar/B/L, and the SAME selected-L
generic quiet capability is retained before the prefix output. ONE L is
fixed before every finite whole history and every positive stopped prefix.
Actual original RLF, total/tag transports and joint product AE measurability
restrict internally, with all representatives, clocks and maps unchanged.
Genuine Osgood uniqueness identifies the prefix's selected canonical
reference with the WHOLE-history reference at every closed prefix time.
Both supplied macro carriers and every resulting physical macro bound
therefore use that SAME whole reference. All-quiet chart/core, provisional
variance and unstable bounds remain honest stopped-prefix inputs. No
prefix flow/reference/result callback, nonexit or quiet selection is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyAllQuietPrefixOtherStopsC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1 MaterialStreamHessian
open HierarchySourceConcentrationC1
open scoped ENNReal Topology

theorem exists_constants_with_allowance_and_gap {q Cfr Ccap c : ℝ} (hq : 3≤q)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hCap:HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda≤Ccap)
    (hc : 0<c) (hcmax : c≤1/4)
    (ε δ r : ℝ)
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
      HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L C0 c δ r C ∧
      ∀ {H : ℝ} (_hH : 0<H) (_hH1 : H≤1)
    {n N : ℕ} (_hnN : n ≤ N)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn H (fun t => canonicalVelocity (Ω t)) X Y)
    (_hΩtr : Flow.ExactTransportOn H Ω Ω₀ X) (_hΩ1 : MemLp Ω₀ 1 volume) (_hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (_htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn H (μ k j) (μ₀ k j) X)
    (_hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (_h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (_hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (_hpos : ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ k j x)
    (_hmass : ∀ k ≤ N, ∀ j, (∫ x : Plane, μ₀ k j x)=1)
    (_hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (_hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 H)).prod (volume : Measure Plane)))
    ,
    let Z:=TransportedCanonicalReference.reference H Ω
    ∀ {T:ℝ} (_hT:0<T) (_hTH:T≤H),
    ∀ (_hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (_hQuiet : ∀k≤N,∀s∈Icc (0:ℝ) (T/Scales.tau q L k),
      let νk:=SourceNormalizationExteriorC1.components 0 (Scales.tau q L k) (Scales.d q L k) (μ k)
      (∃Ak Uk Vk θk:ℝ,∃ξk:Plane,|Ak-1|≤1/16 ∧ |Uk|≤1/16 ∧ |Vk|≤1/16 ∧ ‖ξk‖≤1/16 ∧
        CenteredChart.axesCLM (fun j=>centers νk j s)=FullChartSmooth.inverseTuple ((Ak,Uk,Vk),(θk,ξk))) ∧
      ∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers νk j s) r→νk j s x=0)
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
  obtain ⟨η₀,hη₀,hη01,C,hC,hTechnical,hAll⟩:=HierarchyAllQuietOtherStopsC1.exists_constants_with_allowance_and_gap
    hq hCfr hCap hc hcmax ε δ r hε hδ hδmax hr hrmax degrees
  refine ⟨η₀,hη₀,hη01,C,hC,hTechnical,?_⟩
  intro L₀
  obtain ⟨L,hLower,hL8,hL2,hEta,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,hGeneric,hActual⟩:=hAll L₀
  refine ⟨L,hLower,hL8,hL2,hEta,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,hGeneric,?_⟩
  intro H hH hH1 n N hnN Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ T hT hTH hCarrier hQuiet hVariance Uinit θinit hUinit hDisk A U V θ ξ hA hUbox hV hξ hchart
  have hRef:=TransportedCanonicalReferenceRestrictionC1.reference_eq_on_prefix hT hTH
    hflow hΩtr hΩ1 hΩTop
  have hFlowT:=hflow.restrict hT.le hTH
  have hΩtrT:=hΩtr.restrict hTH
  have htrT (k:ℕ) (hk:k≤N) (j:Fin 4):Flow.ExactTransportOn T (μ k j) (μ₀ k j) X:=
    (htr k hk j).restrict hTH
  have hμT (k:ℕ) (hk:k≤N) (j:Fin 4):AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hμ k hk j) hTH
  have hCarrierT:∀t∈Icc (0:ℝ) T,∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(Scales.R L k:Plane))
        (δ*Scales.R L k)→μ k j t x=0:=by
    intro t ht k hk j
    rw [hRef t ht]
    exact hCarrier t ht k hk j
  have hResult:=hActual hT (hTH.trans hH1) hnN hFlowT hΩtrT hΩ1 hΩTop μ μ₀
    htrT hInit h1 hTop hpos hmass hc hμT hCarrierT hQuiet hVariance Uinit θinit hUinit hDisk
    A U V θ ξ hA hUbox hV hξ hchart
  refine ⟨hResult.1,hResult.2.1,hResult.2.2.1,hResult.2.2.2.1,hResult.2.2.2.2.1,
    hResult.2.2.2.2.2.1,hResult.2.2.2.2.2.2.1,hResult.2.2.2.2.2.2.2.1,?_⟩
  intro t ht
  simpa only [hRef t ht] using hResult.2.2.2.2.2.2.2.2 t ht


theorem exists_constants {q Cfr : ℝ} (hq : 3≤q)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (ε δ r : ℝ)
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
      ∀ {H : ℝ} (_hH : 0<H) (_hH1 : H≤1)
    {n N : ℕ} (_hnN : n ≤ N)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn H (fun t => canonicalVelocity (Ω t)) X Y)
    (_hΩtr : Flow.ExactTransportOn H Ω Ω₀ X) (_hΩ1 : MemLp Ω₀ 1 volume) (_hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (_htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn H (μ k j) (μ₀ k j) X)
    (_hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (_h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (_hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (_hpos : ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ k j x)
    (_hmass : ∀ k ≤ N, ∀ j, (∫ x : Plane, μ₀ k j x)=1)
    (_hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (_hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 H)).prod (volume : Measure Plane)))
    ,
    let Z:=TransportedCanonicalReference.reference H Ω
    ∀ {T:ℝ} (_hT:0<T) (_hTH:T≤H),
    ∀ (_hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (_hQuiet : ∀k≤N,∀s∈Icc (0:ℝ) (T/Scales.tau q L k),
      let νk:=SourceNormalizationExteriorC1.components 0 (Scales.tau q L k) (Scales.d q L k) (μ k)
      (∃Ak Uk Vk θk:ℝ,∃ξk:Plane,|Ak-1|≤1/16 ∧ |Uk|≤1/16 ∧ |Vk|≤1/16 ∧ ‖ξk‖≤1/16 ∧
        CenteredChart.axesCLM (fun j=>centers νk j s)=FullChartSmooth.inverseTuple ((Ak,Uk,Vk),(θk,ξk))) ∧
      ∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers νk j s) r→νk j s x=0)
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
  obtain ⟨η₀,hη₀,hη01,C,hC,_hTechnical,hAll⟩:=exists_constants_with_allowance_and_gap
    hq hCfr (le_refl _) (by norm_num : (0:ℝ)<1/4) (le_refl (1/4:ℝ))
    ε δ r hε hδ hδmax hr hrmax degrees
  refine ⟨η₀,hη₀,hη01,C,hC,?_⟩
  intro L₀
  obtain ⟨L,hLower,hL8,hL2,hEta,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,_hGeneric,hActual⟩:=hAll L₀
  exact ⟨L,hLower,hL8,hL2,hEta,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,hActual⟩

end EulerLean.Patch.HierarchyAllQuietPrefixOtherStopsC1
