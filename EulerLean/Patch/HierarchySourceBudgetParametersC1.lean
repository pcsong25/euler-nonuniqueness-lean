import EulerLean.Patch.HierarchySourceBudgetSmallC1
import EulerLean.Patch.NormalizedSourceReceiverGeometry
import EulerLean.Patch.FiniteSourceBudgetEquivalence

/-!
# One fixed large L gives the actual strict source allowance

Frozen source PDF pp.23--24,34--35,(3.12),(4.9). The literal allowance
C0 is fixed from Cfr and the source phase/entrance constants, BEFORE any
concentration coefficient. The source lambda is EXACTLY2sqrt2. Only then
are Cvar,c and the reference/support/margin constants fixed and ONE L
selected before ALL indices, cutoffs, histories, physical horizons,
normalized prefixes and terminal coordinates. Every prior scale,
variance, distance, schedule and reference margin is retained; strict
4*d_n*r<delta*Rn is DERIVED simultaneously for ALL n.

The same ORIGINAL stopped hierarchy produces actual rotation AC, genuine
literal six-term budget L1 and bounded prefix images internally. Its
actual quantitative total and the proved scalar remainder give strict
REAL source totals<C0 on EVERY prefix. Genuine L1 and boundedness precede
conversion of that SAME total to the extended supremum-plus-lintegral,
which is also strictly below ofReal(C0). No supplied moment/jet/AC/I,
rotation/norm/defect/total bound or cutoff-dependent choice is assumed.

Honest stopped chart, current carriers, physical variance/radius and
remote-component separation remain explicit; this does not improve them,
construct a finite history, prove weighted growth/crossings or finish the
main pair. Later-stage use still requires genuine restriction/restart.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceBudgetParametersC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem exists_one_large_L {q Cfr hStar sEnt CW cw : ℝ} (hq : 3≤q)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0 : 0≤hStar) (hEnt : 0≤sEnt) (hCW : 0≤CW) (hcw : 0<cw)
    (Cvar c B ε δ r : ℝ) (hCvar : 0≤Cvar) (hcsep : 0<c) (hcsepmax : c≤1/2)
    (hB : 0≤B) (hε : 0<ε) (hδ : 0<δ) (hδmax : δ≤1/64)
    (hr : 0<r) (hrmax : r≤1/16) (degrees : Finset ℕ) (L₀ : ℝ) :
    ∃ L : ℝ,L₀≤L ∧ Real.log 8≤L ∧ Real.log 2≤3*Scales.alpha q*L ∧
      (∀ n : ℕ,4*(Scales.d q L n*r)<δ*Scales.R L n) ∧ Scales.ScaleMarginsAt q L ∧
      (∀ m∈degrees,Scales.varianceMarginSup q L m<ε) ∧ Scales.distanceMarginSup q L<ε ∧
      (∑' n : ℕ,Scales.tau q L n*(1+Scales.ell q L n))<ε ∧
      (∀ n : ℕ,B*Scales.ReferenceBox.width q L n<1/16) ∧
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
    (_hVariance : ∀ t ∈ Icc (0 : ℝ) T, (∑ j, variance (μ n j t)) ≤ 4*Cvar*(Scales.a q L n)^2)
    (C : Plane) (Uinit θinit : ℝ) (_hUinit : |Uinit| ≤ 1/16)
    (_hDisk : ∀ i, μ₀ n i =ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (C+Scales.d q L n • CenteredGeometry.configuration 1 Uinit 0 θinit 0 i)),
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
    let C0:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw Vortex.lambda
    AbsolutelyContinuousOnInterval O 0 S ∧
      Integrable (LiteralNormSourceSupport.budget r strength ν Vn O)
        ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
      ∀ σ∈Icc (0:ℝ) S,
        BddAbove (SourceRotationBudget.instantaneous r ν Vn O '' Icc (0:ℝ) σ) ∧
        SourceRotationBudget.total σ r strength ν Vn O<C0 ∧
        ExtendedSourceRotationBudget.total σ r strength ν Vn O<ENNReal.ofReal C0 := by
  obtain ⟨L,hLower,hL8,hL2,hReceiver,hMargins,hVarianceMargin,hDistance,hTime,hBox,_hRem,hNumericAll⟩:=
    HierarchySourceBudgetSmallC1.exists_one_large_L hq hCvar hcsep hCfr hStar0 hEnt hCW hcw
      Vortex.lambda_pos hB hε (half_pos hδ) (8*r) degrees L₀
  have hL0 : 0≤L:=(Scales.L_pos_of_log_eight_le hL8).le
  have hMarginAll : ∀ n : ℕ,4*(Scales.d q L n*r)<δ*Scales.R L n:=
    NormalizedSourceReceiverGeometry.physical_radius_margin hq hL0 hr.le hδ hReceiver
  refine ⟨L,hLower,hL8,hL2,hMarginAll,hMargins,hVarianceMargin,hDistance,hTime,hBox,?_⟩
  intro T hT hT1 n N hnN Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    Z hZAC hZ1 hcarrier hCenters hSame hRadius hVariance C Uinit θinit hUinit hDisk
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let S:=T/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let O:=fun s=>τ*SourceActionRotationC0.rotation τ d (μ n) (time 0 τ s)
  let C0:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw Vortex.lambda
  have hτ : 0<τ:=Scales.tau_pos q L n
  intro hSupp A U V θ ξ hA hU hV hξ hchart
  have hData:=HierarchySourceTotalBudgetC1.bound hT hT1 hq hL8 hL2 hδ hδmax hCvar hr hrmax
    hcsep hcsepmax hnN (hMarginAll n) hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    Z hZAC hZ1 hcarrier hCenters hSame hRadius hVariance C Uinit θinit hUinit hDisk
    hSupp A U V θ ξ hA hU hV hξ hchart
  have hC0 : 0<C0:=by
    have hGap:=HierarchySourceBudgetSmallC1.allowance_gap hCfr hStar0 hEnt hCW hcw Vortex.lambda_pos
    have hShape0 : 0≤HierarchySourceDefectBoundC1.shapeConstant:=
      (by norm_num : (0:ℝ)≤1).trans HierarchySourceDefectBoundC1.one_le_shapeConstant
    dsimp only [C0]
    linarith only [hGap,hShape0]
  refine ⟨hData.1,hData.2.1,?_⟩
  intro σ hσ
  have hClock : τ*σ≤T:=by
    have hh:=mul_le_mul_of_nonneg_left hσ.2 hτ.le
    change τ*σ≤τ*(T/τ) at hh
    simpa only [mul_div_cancel₀ _ hτ.ne'] using hh
  have hNumeric:=hNumericAll n T σ (U σ) Uinit ⟨hT.le,hT1⟩ hσ.1 hClock (hU σ hσ)
  have hReal : SourceRotationBudget.total σ r strength ν Vn O<C0:=
    (hData.2.2 σ hσ).2.trans_lt hNumeric
  have hI : Integrable (LiteralNormSourceSupport.budget r strength ν Vn O)
      ((volume : Measure ℝ).restrict (Icc 0 σ)):=
    hData.2.1.mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl hσ.2) le_rfl)
  refine ⟨(hData.2.2 σ hσ).1,hReal,?_⟩
  rw [FiniteSourceBudgetEquivalence.total_eq_ofReal hσ.1 strength ν Vn O hI (hData.2.2 σ hσ).1]
  exact (ENNReal.ofReal_lt_ofReal_iff hC0).mpr hReal

end EulerLean.Patch.HierarchySourceBudgetParametersC1
