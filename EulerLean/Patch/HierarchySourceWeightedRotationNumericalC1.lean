import EulerLean.Patch.HierarchySourceUncappedRotationPrefixC1
import EulerLean.Patch.HierarchySourceBudgetSmallC1

/-!
Actual native weighted rotation cost from provisional stopped data.
The complete original transport header is retained.  The earlier physical
macro/center/radius/variance rows and actual initial disks supply the genuine
midpoint estimate from physical zero; native action positivity alone does not.
No incoming rotation law, offset envelope, numerical allowance or improved
variance is assumed.  The original tin/tau clock and own cutoff are unchanged.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceWeightedRotationNumericalC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex ConfigurationField
open scoped ENNReal Topology

theorem weighted_numerical_prefix {T q L δ S : ℝ} (hT : 0 < T) (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hScale : Real.log 2 ≤ 3*Scales.alpha q*L) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    {n N : ℕ} (hnN : n ≤ N) (hS : 0 ≤ S) {tin : ℝ} (htin : 0 ≤ tin)
    (hEnd : tin+Scales.tau q L n*S ≤ T)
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
    (hT1 : T ≤ 1) {Cquiet : ℝ} (hCquiet : 0 ≤ Cquiet)
    (Z : ℝ → Plane)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ i, ∀ᵐ x∂(volume : Measure Plane),
      x∉Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k i t x=0)
    (hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, centers (μ n) i t∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hRadius : ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
      ‖centers (μ n) i t-Vortex.centroid (centers (μ n) 0 t) (centers (μ n) 1 t)
        (centers (μ n) 2 t) (centers (μ n) 3 t)‖≤2*Scales.d q L n)
    (hVariance : ∀ t ∈ Icc (0 : ℝ) T,
      (∑ i, CorrectedEnergyStatic.variance (μ n i t))≤8*Cquiet*(Scales.a q L n)^2)
    (Cinit : Plane) (Ainit Uinit Vinit θinit : ℝ)
    (hDisk : ∀ i, μ₀ n i=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (Cinit+Scales.d q L n • CenteredGeometry.configuration Ainit Uinit Vinit θinit 0 i)) :
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
    let y := fun z i=>centers ν i z
    let A := fun z=>Intrinsic.A (CenteredChart.axesCLM (y z)).1.1 (CenteredChart.axesCLM (y z)).1.2
    let O := fun z=>τ*SourceActionRotationC0.rotation τ d (μ n) (time tin τ z)
    let I := fun z=>∑ i, CorrectedEnergyStatic.variance (ν i z)
    (∀ z∈Icc (0 : ℝ) S, (1/2 : ℝ)≤A z) →
    AbsolutelyContinuousOnInterval A 0 S ∧ AbsolutelyContinuousOnInterval O 0 S ∧
    Integrable (fun z=>|deriv O z|) ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
    ContinuousOn I (Icc (0 : ℝ) S) ∧
    (∀ z∈Icc (0 : ℝ) S,
      ‖(CenteredChart.axesCLM (y z)).2‖^2≤
        HierarchySourceMidpointScaleC1.offsetConstant (2*Cquiet)*(τ*Scales.h L^Scales.beta q) ∧
      I z≤8*Cquiet*(Scales.eta q L n)^2) ∧
    ∀ r : ℝ, 0<r → r≤1/16 → 4*(d*r)<δ*Scales.R L n →
    (∀ z∈Ioo (0 : ℝ) S, ∀ i, ∀ᵐ x∂(volume : Measure Plane),
      x∉Metric.ball (centers ν i z) r → ν i z x=0) →
    (∀ z∈Ioo (0 : ℝ) S, ∀ i j, j≠i → (1/2 : ℝ)≤‖centers ν i z-centers ν j z‖) →
    (∀ z∈Ioo (0 : ℝ) S, ‖(CenteredChart.axesCLM (y z)).1.1‖≤3/2) →
    (∀ z∈Ioo (0 : ℝ) S, ‖(CenteredChart.axesCLM (y z)).1.2‖≤3/2) →
    (∀ z∈Ioo (0 : ℝ) S, ‖(CenteredChart.axesCLM (y z)).2‖≤1/16) →
    (∀ z∈Ioo (0 : ℝ) S, 3/4≤‖(CenteredChart.axesCLM (y z)).1.1-(CenteredChart.axesCLM (y z)).1.2‖) →
    (∀ z∈Ioo (0 : ℝ) S, 3/4≤‖(CenteredChart.axesCLM (y z)).1.1+(CenteredChart.axesCLM (y z)).1.2‖) →
    ∀ σ∈Icc (0 : ℝ) S, ∀ w : ℝ→ℝ, ContinuousOn w (Icc (0 : ℝ) σ) →
      (∀ z∈Icc (0 : ℝ) σ, 0≤w z) →
      AbsolutelyContinuousOnInterval O 0 σ ∧
      Integrable (fun z=>w z*|deriv O z|) ((volume : Measure ℝ).restrict (Icc 0 σ)) ∧
      Integrable (fun z=>w z*‖(CenteredChart.axesCLM (y z)).2‖^2) ((volume : Measure ℝ).restrict (Icc 0 σ)) ∧
      Integrable (fun z=>w z*I z) ((volume : Measure ℝ).restrict (Icc 0 σ)) ∧
      (∫ z in 0..σ, w z*|deriv O z|)≤
        384*(∫ z in 0..σ, w z*‖(CenteredChart.axesCLM (y z)).2‖^2)+
        (2304*τ*Scales.h L^Scales.beta q)*(∫ z in 0..σ, w z)+
        (24*(8192+256*(Scales.positionRatio q L n)^3))*(∫ z in 0..σ, w z*I z) ∧
      (∫ z in 0..σ, w z*|deriv O z|)≤
        4*HierarchySourceActionIntegralC1.actionConstant (2*Cquiet)*
          (τ*Scales.h L^Scales.beta q+(Scales.eta q L n)^2)*(∫ z in 0..σ, w z) ∧
      (∀ c : ℝ, 0<c → (∀ z∈Icc (0 : ℝ) σ, w z≤1) →
        (∫ z in 0..σ, w z*|deriv O z|)≤
          HierarchySourceBudgetSmallC1.remainderCoefficient (2*Cquiet) c*Scales.SourceErrorSmall.cost q L n) := by
  dsimp only
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let y := fun z i=>centers ν i z
  let A := fun z=>Intrinsic.A (CenteredChart.axesCLM (y z)).1.1 (CenteredChart.axesCLM (y z)).1.2
  let O := fun z=>τ*SourceActionRotationC0.rotation τ d (μ n) (time tin τ z)
  let I := fun z=>∑ i, CorrectedEnergyStatic.variance (ν i z)
  let Cvar := 2*Cquiet
  let Kx := HierarchySourceMidpointScaleC1.offsetConstant Cvar
  have hd : 0<d := Scales.d_pos q L n
  have hτ : 0<τ := Scales.tau_pos q L n
  have hL0 : 0≤L := (Scales.L_pos_of_log_eight_le hL).le
  have hCv : 0≤Cvar := mul_nonneg (by norm_num) hCquiet
  have hKx : 0≤Kx := (sq_nonneg _).trans (le_max_right _ _)
  have hH0 : 0≤Scales.h L^Scales.beta q := (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hEta0 : 0≤(Scales.eta q L n)^2 := sq_nonneg _
  have hX0 : 0≤τ*Scales.h L^Scales.beta q := mul_nonneg hτ.le hH0
  have hVariance' (t : ℝ) (ht : t∈Icc (0 : ℝ) T) :
      (∑ i, CorrectedEnergyStatic.variance (μ n i t))≤4*Cvar*(Scales.a q L n)^2 := by
    simpa only [Cvar,show (4 : ℝ)*(2*Cquiet)=8*Cquiet by ring] using hVariance t ht
  have hMid := HierarchySourceMidpointScaleC1.bound hT hT1 hq hL hScale hδ hδmax hCv hnN
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass (hc n hnN) (hμ n hnN)
    Z hcarrier hCenters hRadius hVariance' Cinit Ainit Uinit Vinit θinit hDisk
  have hTime (z : ℝ) (hz : z∈Icc (0 : ℝ) S) : time tin τ z∈Icc (0 : ℝ) T := by
    dsimp only [time]
    exact ⟨add_nonneg htin (mul_nonneg hτ.le hz.1),
      (add_le_add_right (mul_le_mul_of_nonneg_left hz.2 hτ.le) tin).trans (by simpa only [add_comm] using hEnd)⟩
  have hPower : Scales.h L^(3*Scales.beta q)*Scales.R L n^(9*Scales.alpha q)≤Scales.h L^Scales.beta q := by
    rw [show 3*Scales.beta q=Scales.beta q+2*Scales.beta q by ring]
    exact Scales.ExteriorClockCosts.h_power_radius_le hL0
      (mul_nonneg (by norm_num) (Scales.beta_pos hq).le)
      (mul_nonneg (by norm_num) (Scales.alpha_pos hq).le) n
  intro hLower
  obtain ⟨hyAC,hAxesAC,hAAC,hOAC,hOI,hIC,hClosed⟩ :=
    HierarchySourceUncappedRotationPrefixC1.prefix_regularity hT hq hL hScale hδ hδmax hnN hS htin hEnd
      hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ hLower
  have hActual (z : ℝ) (hz : z∈Icc (0 : ℝ) S) :
      ‖(CenteredChart.axesCLM (y z)).2‖^2≤Kx*(τ*Scales.h L^Scales.beta q) ∧
      I z≤4*Cvar*(Scales.eta q L n)^2 := by
    have hM := SourceNormalizedMidpointC1.at_time hd hflow (fun i=>htr n hnN i) (hTop n hnN)
      (hTime z hz) (fun _=>Z (time tin τ z)+(Scales.R L n : Plane)) (fun _=>δ*Scales.R L n)
      (hcarrier _ (hTime z hz) n hnN)
    have hXiRate : ‖(CenteredChart.axesCLM (y z)).2‖^2/τ≤Kx*Scales.h L^Scales.beta q := by
      rw [hM.2.2.2.1]
      exact ((hMid _ (hTime z hz)).2.2).trans
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hPower hKx)
    have hIeq : I z=(Scales.eta q L n)^2*((∑ i, CorrectedEnergyStatic.variance (μ n i (time tin τ z)))/(Scales.a q L n)^2) :=
      (hClosed z hz).2.2.2.2
    have hVar : (∑ i, CorrectedEnergyStatic.variance (μ n i (time tin τ z)))/(Scales.a q L n)^2≤4*Cvar :=
      (div_le_iff₀ (sq_pos_of_pos (Scales.a_pos q L n))).mpr (hVariance' _ (hTime z hz))
    refine ⟨((div_le_iff₀ hτ).mp hXiRate).trans_eq (by ring),?_⟩
    rw [hIeq]
    exact (mul_le_mul_of_nonneg_left hVar (sq_nonneg _)).trans_eq (by ring)
  have hAll := HierarchySourceUncappedRotationPrefixC1.weighted_prefix
    hT hq hL hScale hδ hδmax hnN hS htin hEnd hflow hΩtr hΩ1 hΩTop
    μ μ₀ htr hInit h1 hTop hpos hmass hc hμ hLower
  refine ⟨hAAC,hOAC,hOI,hIC,?_,?_⟩
  · intro z hz
    simpa only [Cvar,show (4 : ℝ)*(2*Cquiet)=8*Cquiet by ring] using hActual z hz
  intro r hr hrmax hMargin hCore hSep hz hw hξ hm hp σ hσ w hwC hwNon
  have hNativeCarrier (z : ℝ) (hz : z∈Ioo (0 : ℝ) S) := hcarrier _ (hTime z (Ioo_subset_Icc_self hz))
  have hNativeCenters (z : ℝ) (hz : z∈Ioo (0 : ℝ) S) := hCenters _ (hTime z (Ioo_subset_Icc_self hz))
  obtain ⟨hOU,hWDO,hWX,hWV,hUncapped⟩ := hAll.2.2.2.2 (fun z=>Z (time tin τ z)) r hr hrmax
    hMargin hNativeCarrier hNativeCenters hCore hSep hz hw hξ hm hp σ hσ w hwC hwNon
  have hWI : IntervalIntegrable w volume 0 σ := hwC.intervalIntegrable_of_Icc hσ.1
  have hW0 : 0≤∫ z in 0..σ,w z := intervalIntegral.integral_nonneg hσ.1 hwNon
  have hWXI := (intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1).mpr hWX
  have hWVI := (intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1).mpr hWV
  have hWXle : (∫ z in 0..σ,w z*‖(CenteredChart.axesCLM (y z)).2‖^2)≤
      (Kx*(τ*Scales.h L^Scales.beta q))*(∫ z in 0..σ,w z) := by
    have hB := intervalIntegral.integral_mono_on hσ.1 hWXI
      (hWI.mul_const (Kx*(τ*Scales.h L^Scales.beta q))) (fun z hzσ=>
        mul_le_mul_of_nonneg_left (hActual z ⟨hzσ.1,hzσ.2.trans hσ.2⟩).1 (hwNon z hzσ))
    simpa only [intervalIntegral.integral_mul_const,mul_comm] using hB
  have hWVle : (∫ z in 0..σ,w z*I z)≤
      (4*Cvar*(Scales.eta q L n)^2)*(∫ z in 0..σ,w z) := by
    have hB := intervalIntegral.integral_mono_on hσ.1 hWVI
      (hWI.mul_const (4*Cvar*(Scales.eta q L n)^2)) (fun z hzσ=>
        mul_le_mul_of_nonneg_left (hActual z ⟨hzσ.1,hzσ.2.trans hσ.2⟩).2 (hwNon z hzσ))
    simpa only [intervalIntegral.integral_mul_const,mul_comm] using hB
  have hp1 : Scales.positionRatio q L n≤1 := (Scales.positionRatio_le_one_eighth hq hL n).trans (by norm_num)
  have hp3 : (Scales.positionRatio q L n)^3≤1 :=
    pow_le_one₀ (Scales.positionRatio_pos q L n).le hp1
  have hp0 : 0≤Scales.positionRatio q L n := (Scales.positionRatio_pos q L n).le
  have hC0 : 0≤24*(8192+256*(Scales.positionRatio q L n)^3) := by positivity
  have hC : 24*(8192+256*(Scales.positionRatio q L n)^3)≤24*(8192+256) := by nlinarith only [hp3]
  have hV0 : 0≤(4*Cvar*(Scales.eta q L n)^2)*(∫ z in 0..σ,w z) := by positivity
  have hLast := (mul_le_mul_of_nonneg_left hWVle hC0).trans (mul_le_mul_of_nonneg_right hC hV0)
  have hNumerical : (∫ z in 0..σ,w z*|deriv O z|)≤
      4*HierarchySourceActionIntegralC1.actionConstant Cvar*(τ*Scales.h L^Scales.beta q+(Scales.eta q L n)^2)*
        (∫ z in 0..σ,w z) := by
    have hB := hUncapped.trans (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hWXle (by norm_num : (0 : ℝ)≤384)) le_rfl) hLast)
    have hY0 : 0≤(Scales.eta q L n)^2 := sq_nonneg _
    have hCross : 0≤384*Kx*(Scales.eta q L n)^2+2304*(Scales.eta q L n)^2+
        96*Cvar*(8192+256)*(τ*Scales.h L^Scales.beta q) := by positivity
    have hDiff := mul_nonneg hCross hW0
    dsimp only [HierarchySourceActionIntegralC1.actionConstant] at hB ⊢
    dsimp only [Kx] at hB hDiff
    nlinarith only [hB,hDiff]
  refine ⟨hOU,hWDO,hWX,hWV,hUncapped,hNumerical,?_⟩
  intro c hcpos hwOne
  have hWle : (∫ z in 0..σ,w z)≤σ := by
    have hh := intervalIntegral.integral_mono_on hσ.1 hWI
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ=>(1 : ℝ)) volume 0 σ) hwOne
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] using hh
  have hAct0 : 0≤HierarchySourceActionIntegralC1.actionConstant Cvar := by
    change 0≤96*Kx+576+24*Cvar*(8192+256)
    positivity
  have hClock : τ*σ≤1 := by
    have hD := mul_le_mul_of_nonneg_left hσ.2 hτ.le
    linarith only [hD,hEnd,hT1,htin]
  have hCost : Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ≤Scales.SourceErrorSmall.cost q L n := by
    dsimp only [Scales.SourceErrorSmall.cost]
    exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
      (Real.rpow_pos_of_pos (Scales.R_pos L n) _).le)
  have hShape0 : 0≤HierarchySourceDefectBoundC1.shapeConstant :=
    (by norm_num : (0 : ℝ)≤1).trans HierarchySourceDefectBoundC1.one_le_shapeConstant
  have hStableShape0 : 0≤HierarchySourceStableBoundC1.shapeConstant :=
    (Classical.choose_spec HierarchySourceShapeDynamicsC1.exists_bound).1.le
  have hStable0 : 0≤HierarchySourceStableBoundC1.stableConstant Cvar := by
    change 0≤HierarchySourceStableBoundC1.shapeConstant*(Kx+1+4*Cvar*(8192+256))
    positivity
  have hCoefficient : 4*HierarchySourceActionIntegralC1.actionConstant Cvar≤
      HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c := by
    have hRest : 0≤64+(65856+131072/c)+
        (5/3 : ℝ)*HierarchySourceDefectBoundC1.shapeConstant*HierarchySourceStableBoundC1.stableConstant Cvar+
        HierarchySourceDefectBoundC1.shapeConstant*Kx+256+4*Cvar*(8192+256) := by positivity
    dsimp only [HierarchySourceBudgetSmallC1.remainderCoefficient]
    change 4*HierarchySourceActionIntegralC1.actionConstant Cvar≤_
    dsimp only [Kx] at hRest
    linarith only [hRest]
  calc
    _≤4*HierarchySourceActionIntegralC1.actionConstant Cvar*
        (τ*Scales.h L^Scales.beta q+(Scales.eta q L n)^2)*σ :=
      hNumerical.trans (mul_le_mul_of_nonneg_left hWle (by positivity))
    _=4*HierarchySourceActionIntegralC1.actionConstant Cvar*
        (Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*(τ*σ) := by field_simp [hτ.ne']
    _≤4*HierarchySourceActionIntegralC1.actionConstant Cvar*
        (Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ) :=
      mul_le_of_le_one_right (by positivity) hClock
    _≤4*HierarchySourceActionIntegralC1.actionConstant Cvar*Scales.SourceErrorSmall.cost q L n :=
      mul_le_mul_of_nonneg_left hCost (by positivity)
    _≤HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n :=
      mul_le_mul_of_nonneg_right hCoefficient
        ((add_nonneg hH0 (div_nonneg hEta0 hτ.le)).trans hCost)

end EulerLean.Patch.HierarchySourceWeightedRotationNumericalC1
