import EulerLean.Patch.HierarchySourceMidpointScaleC1
import EulerLean.Patch.HierarchySourcePhysicalActionRateC1
import EulerLean.Patch.HierarchyNormalizedSourceSpatialBounds
import EulerLean.Patch.SourceNormalizedMidpointC1
import EulerLean.Patch.CanonicalSourceActionRotationC0

/-!
# Actual physical source action variation budget

Source PDF pp.21,33--35,(3.1),(4.6)--(4.7). ORIGINAL canonical-total/tag
transport and the SAME initial signed partition produce the actual action
jet. Source chart geometry on the honest stopped interval derives every
pair/axis guard; no centroid or action derivative is prescribed.

The true physical midpoint estimate and its actual normalized offset
identity bound the offset-square cost. Genuine current moment rows give
TOTAL normalized variance from TOTAL PHYSICAL variance before the exact
source Hessian norm is bounded by256*h^3. ONE explicit coefficient depends
only on the fixed Cvar and precedes every scale/cutoff/phase/history.

The SAME original disks give A(0)=1. Original canonical transport derives
action AC and true derivative L1 BEFORE integration of the pointwise bound.
Every physical closed prefix then has both action-variation and endpoint
bounds CA*(h^beta+eta_n^2/tau_n)*t. All clocks and positive-minus-negative
action signs remain literal. No numerical action budget, action jet/AC,
Pe, rotation allowance, simultaneous bootstrap improvement or finite-history
construction is assumed. Honest stopped carriers, source chart, small-core
support, mean-radius2d and physical variance control remain visible inputs.
-/

set_option autoImplicit false

noncomputable section
namespace EulerLean.Patch.HierarchySourceActionIntegralC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1
open scoped ENNReal Topology

def actionConstant (Cvar : ℝ) : ℝ :=
  96*HierarchySourceMidpointScaleC1.offsetConstant Cvar+576+24*Cvar*(8192+256)

private theorem offset_nonneg (Cvar : ℝ) :
    0 ≤ HierarchySourceMidpointScaleC1.offsetConstant Cvar :=
  (sq_nonneg _).trans (le_max_right _ _)

private theorem action_of_centers {d : ℝ} {μ ν : Fin 4 → ℝ → Plane → ℝ} {s t : ℝ}
    (hC : ∀ j, centers ν j s=d⁻¹ • centers μ j t) :
    Intrinsic.A (CenteredChart.axesCLM (fun j => centers ν j s)).1.1
      (CenteredChart.axesCLM (fun j => centers ν j s)).1.2=SourceActionRotationC0.action d μ t := by
  have hhalf (a b : Plane) : (d⁻¹ • a-d⁻¹ • b)/(2 : Plane)=(2*d)⁻¹ • (a-b) := by
    simp only [Complex.real_smul,div_eq_mul_inv]
    push_cast
    simp only [mul_inv_rev]
    ring
  change Intrinsic.A ((centers ν 0 s-centers ν 1 s)/(2 : Plane))
    ((centers ν 2 s-centers ν 3 s)/(2 : Plane))=_
  simp_rw [hC]
  exact congrArg₂ Intrinsic.A (hhalf _ _) (hhalf _ _)

/-- Every INTERIOR physical query has the genuine source action-rate bound. -/
theorem rate_bound {T q L δ Cvar r : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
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
    (C : Plane) (U0 V0 θ0 : ℝ)
    (hDisk : ∀ i, μ₀ n i =ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (C+Scales.d q L n • CenteredGeometry.configuration 1 U0 V0 θ0 0 i)) :
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let S := T/τ
    let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
    (∀ s ∈ Icc (0 : ℝ) S, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
    (∀ s ∈ Icc (0 : ℝ) S, ∃ A U V θ : ℝ, ∃ ξ : Plane,
      |A-1| ≤ 1/16 ∧ |U| ≤ 1/16 ∧ |V| ≤ 1/16 ∧ ‖ξ‖ ≤ 1/16 ∧
      CenteredChart.axesCLM (fun j => centers ν j s)=FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ))) →
    ∀ t ∈ Ioo (0 : ℝ) T,
      |deriv (SourceActionRotationC0.action d (μ n)) t| ≤
        actionConstant Cvar*(Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ) := by
  dsimp only
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let S := T/τ
  let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let un := velocity 0 τ d (fun t => canonicalVelocity (Ω t))
  let Vn := ClusterVarianceDynamics.exteriorField strength ν un
  have hd : 0 < d := Scales.d_pos q L n
  have hτ : 0 < τ := Scales.tau_pos q L n
  have hS : 0 ≤ S := div_nonneg hT.le hτ.le
  have hEnd : (0 : ℝ)+τ*S=T := by dsimp only [S];field_simp;ring
  have hε (j : Fin 4) : |strength j|=1 := by fin_cases j <;> norm_num [strength]
  have hMid := HierarchySourceMidpointScaleC1.bound hT hT1 hq hL hScale hδ hδmax hCvar hnN
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass (hc n hnN) (hμ n hnN)
    Z hcarrier hCenters hRadius hVariance C 1 U0 V0 θ0 hDisk
  have hSpatial := HierarchyNormalizedSourceSpatialBounds.norm_bounds hT.le hq hL hScale hδ.le hδmax hr
    hnN hMargin strength hε hZ hflow hΩtr μ μ₀ htr hInit h1 hTop hpos hmass hcarrier hCenters
    0 S (by norm_num) hS hEnd.le
  have hL0 : 0 ≤ L := (Scales.L_pos_of_log_eight_le hL).le
  have hh1 : Scales.h L ≤ 1 := by rw [Scales.h,Real.exp_le_one_iff];linarith
  have hh3 : (Scales.h L)^3 ≤ 1 := by
    simpa using pow_le_one₀ (Scales.h_pos L).le hh1 (n := 3)
  have hPower : Scales.h L^(3*Scales.beta q)*Scales.R L n^(9*Scales.alpha q) ≤
      Scales.h L^Scales.beta q := by
    rw [show 3*Scales.beta q=Scales.beta q+2*Scales.beta q by ring]
    exact Scales.ExteriorClockCosts.h_power_radius_le hL0
      (mul_nonneg (by norm_num) (Scales.beta_pos hq).le)
      (mul_nonneg (by norm_num) (Scales.alpha_pos hq).le) n
  intro hSupp hChart t ht
  let s := t/τ
  have hs : s ∈ Ioo (0 : ℝ) S := ⟨div_pos ht.1 hτ,(div_lt_div_iff_of_pos_right hτ).mpr ht.2⟩
  have htC := Ioo_subset_Icc_self ht
  have hsC := Ioo_subset_Icc_self hs
  have hTime : time 0 τ s=t := by dsimp only [time,s];field_simp;ring
  have hTimeP : time 0 (Scales.tau q L n) s=t := hTime
  have hTimeC : time 0 τ s ∈ Icc (0 : ℝ) T := by rw [hTime];exact htC
  obtain ⟨A,U,V,θ,ξ,hA,hU,hV,hξ,hchart⟩ := hChart s hsC
  have hPair := ChartBounds.fromSaddle_pair_bounds A U V θ hA hU hV
  have hAxes : (CenteredChart.axesCLM (fun j => centers ν j s)).1=Reconstruction.fromSaddle A U V θ :=
    congrArg Prod.fst hchart
  have hXi : (CenteredChart.axesCLM (fun j => centers ν j s)).2=ξ := congrArg Prod.snd hchart
  have hrec := OffsetErrors.configuration_reconstruction (fun j => centers ν j s)
  have hPointDiff (i j : Fin 4) : centers ν i s-centers ν j s=
      CenteredGeometry.configuration A U V θ ξ i-CenteredGeometry.configuration A U V θ ξ j := by
    have hi := congrFun hrec i
    have hj := congrFun hrec j
    rw [hchart] at hi hj
    change _+CenteredGeometry.configuration A U V θ ξ i=_ at hi
    change _+CenteredGeometry.configuration A U V θ ξ j=_ at hj
    rw [←hi,←hj]
    abel
  have hsep (i j : Fin 4) (hij : j ≠ i) : (1/2 : ℝ) ≤ ‖centers ν i s-centers ν j s‖ := by
    rw [hPointDiff]
    exact (CenteredGeometry.source_box_geometry A U V θ ξ hA hU hV hξ).2.2 i j hij.symm
  have hPhysical := (HierarchySourcePhysicalActionRateC1.physical_action_rate hT hq hL hScale hδ hδmax
    hnN hS (by norm_num : (0:ℝ)≤0) hEnd.le hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    s hs (Z t) (by simpa only [hTimeP] using hcarrier t htC)
    (by simpa only [hTimeP] using hCenters t htC) r (1/2) hr (by norm_num)
    (by norm_num at hrmax ⊢;exact hrmax) hMargin (hSupp s hsC) hsep
    (by rw [hAxes];exact hPair.1) (by rw [hAxes];exact hPair.2.1)
    (by rw [hXi];exact hξ) (by rw [hAxes];exact hPair.2.2.2.2.1)
    (by rw [hAxes];exact hPair.2.2.2.2.2)).2
  rw [hTime] at hPhysical
  have hOffset := SourceNormalizedMidpointC1.at_time hd hflow (fun j => htr n hnN j)
    (hTop n hnN) hTimeC (fun _ => Z t+(Scales.R L n : Plane)) (fun _ => δ*Scales.R L n)
    (by simpa only [hTime] using hcarrier t htC n hnN)
  have hXiRate : ‖(CenteredChart.axesCLM (fun j => centers ν j s)).2‖^2/τ ≤
      HierarchySourceMidpointScaleC1.offsetConstant Cvar*Scales.h L^Scales.beta q := by
    rw [hOffset.2.2.2.1]
    rw [hTime]
    exact ((hMid t htC).2.2).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hPower (offset_nonneg Cvar))
  have hp (j : Fin 4) := ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t htC)
    (htr n hnN j t htC) (memLp_one_iff_integrable.mp (h1 n hnN j)) (hpos n hnN j)
  have hMom (j : Fin 4) := SourceProbabilityMoments.variance_and_twentyFourth hd
    ((Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j) (hTop n hnN j) t htC).1)
    (hcarrier t htC n hnN j) (hp j).2.1
  have hVar : (∑ j,variance (ν j s)) ≤ 4*Cvar*(Scales.eta q L n)^2 := by
    have heq : (∑ j,variance (ν j s))=d⁻¹^2*(∑ j,variance (μ n j t)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simpa only [ν,SourceNormalizationExteriorC1.components,hTime] using (hMom j).2.2.1
    rw [heq]
    calc
      _ ≤ d⁻¹^2*(4*Cvar*(Scales.a q L n)^2) :=
        mul_le_mul_of_nonneg_left (hVariance t htC) (sq_nonneg _)
      _ = _ := by dsimp only [Scales.a,d];field_simp [Scales.d_pos q L n |>.ne']
  have hVar0 : 0 ≤ ∑ j,variance (ν j s) := Finset.sum_nonneg fun j _ => by
    simpa only [ν,SourceNormalizationExteriorC1.components,hTime] using (hMom j).2.2.2.2.1
  have hH : SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s ≤ 256 :=
    ((hSpatial s hsC).2.2.2.2.2).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hh3 (by norm_num : (0:ℝ)≤256))
  have hErr : (6/τ)*(1024/(1/2 : ℝ)^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
      (∑ j,variance (ν j s)) ≤ (24*Cvar*(8192+256))*((Scales.eta q L n)^2/τ) := by
    have hc0 : 0 ≤ (6/τ : ℝ) := div_nonneg (by norm_num) hτ.le
    calc
      _ ≤ (6/τ)*(8192+256)*(∑ j,variance (ν j s)) := by
        apply mul_le_mul_of_nonneg_right _ hVar0
        apply mul_le_mul_of_nonneg_left _ hc0
        norm_num
        linarith only [hH]
      _ ≤ (6/τ)*(8192+256)*(4*Cvar*(Scales.eta q L n)^2) :=
        mul_le_mul_of_nonneg_left hVar (mul_nonneg hc0 (by norm_num))
      _ = _ := by ring
  have hOff : (96/τ)*‖(CenteredChart.axesCLM (fun j => centers ν j s)).2‖^2 ≤
      96*HierarchySourceMidpointScaleC1.offsetConstant Cvar*Scales.h L^Scales.beta q := by
    simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_left hXiRate (by norm_num : (0:ℝ)≤96)
  have hB0 : 0 ≤ Scales.h L^Scales.beta q := (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hEta0 : 0 ≤ (Scales.eta q L n)^2/τ := div_nonneg (sq_nonneg _) hτ.le
  have hOffset0 := offset_nonneg Cvar
  have hC0 : 0 ≤ 96*HierarchySourceMidpointScaleC1.offsetConstant Cvar+576 := by positivity
  have hD0 : 0 ≤ 24*Cvar*(8192+256) := by positivity
  calc
    _ ≤ (96/τ)*‖(CenteredChart.axesCLM (fun j => centers ν j s)).2‖^2+
        576*Scales.h L^Scales.beta q+(6/τ)*(1024/(1/2 : ℝ)^3+
        SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*(∑ j,variance (ν j s)) := hPhysical
    _ ≤ (96*HierarchySourceMidpointScaleC1.offsetConstant Cvar+576)*Scales.h L^Scales.beta q+
        (24*Cvar*(8192+256))*((Scales.eta q L n)^2/τ) := by linarith only [hOff,hErr]
    _ ≤ _ := by dsimp only [actionConstant];nlinarith [mul_nonneg hC0 hEta0,mul_nonneg hD0 hB0]

/-- Actual initial action, AC, derivative L1 and every CLOSED-prefix budget. -/
theorem bound {T q L δ Cvar r : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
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
    (C : Plane) (U0 V0 θ0 : ℝ)
    (hDisk : ∀ i, μ₀ n i =ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (C+Scales.d q L n • CenteredGeometry.configuration 1 U0 V0 θ0 0 i)) :
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let S := T/τ
    let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
    (∀ s ∈ Icc (0 : ℝ) S, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
    (∀ s ∈ Icc (0 : ℝ) S, ∃ A U V θ : ℝ, ∃ ξ : Plane,
      |A-1| ≤ 1/16 ∧ |U| ≤ 1/16 ∧ |V| ≤ 1/16 ∧ ‖ξ‖ ≤ 1/16 ∧
      CenteredChart.axesCLM (fun j => centers ν j s)=FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ))) →
    SourceActionRotationC0.action d (μ n) 0=1 ∧
      AbsolutelyContinuousOnInterval (SourceActionRotationC0.action d (μ n)) 0 T ∧
      Integrable (fun t => |deriv (SourceActionRotationC0.action d (μ n)) t|)
        ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ t ∈ Ioo (0 : ℝ) T, |deriv (SourceActionRotationC0.action d (μ n)) t| ≤
        actionConstant Cvar*(Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        (∫ z in 0..t, |deriv (SourceActionRotationC0.action d (μ n)) z|) ≤
          actionConstant Cvar*(Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*t ∧
        |SourceActionRotationC0.action d (μ n) t-1| ≤
          actionConstant Cvar*(Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*t := by
  dsimp only
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let S := T/τ
  let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let Af := SourceActionRotationC0.action d (μ n)
  let K := actionConstant Cvar*(Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)
  have hd : 0 < d := Scales.d_pos q L n
  have hτ : 0 < τ := Scales.tau_pos q L n
  intro hSupp hChart
  have hRate : ∀ t ∈ Ioo (0 : ℝ) T, |deriv Af t| ≤ K :=
    rate_bound hT hT1 hq hL hScale hδ hδmax hCvar hr hrmax hnN hMargin
      hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ Z hZ hcarrier hCenters
      hRadius hVariance C U0 V0 θ0 hDisk hSupp hChart
  have hChartP (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : (1/2 : ℝ) ≤ Af t := by
    let s := t/τ
    have hs : s ∈ Icc (0 : ℝ) S :=
      ⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
    have hTime : time 0 τ s=t := by dsimp only [time,s];field_simp;ring
    have hTimeC : time 0 τ s ∈ Icc (0 : ℝ) T := by rw [hTime];exact ht
    have hMom := SourceNormalizedMidpointC1.at_time hd hflow (fun j => htr n hnN j)
      (hTop n hnN) hTimeC (fun _ => Z t+(Scales.R L n : Plane)) (fun _ => δ*Scales.R L n)
      (by simpa only [hTime] using hcarrier t ht n hnN)
    have hEq := action_of_centers (fun j => (hMom.1 j).2.2)
    rw [hTime] at hEq
    obtain ⟨A,U,V,θ,ξ,hA,hU,hV,_,hchart⟩ := hChart s hs
    have hA0 : 0 < A := by have hh := abs_le.mp hA;linarith
    have hcoord := (Reconstruction.fromSaddle_coordinates A U V θ hA0 hU hV).1
    have hAxes := congrArg Prod.fst hchart
    change (1/2 : ℝ) ≤ SourceActionRotationC0.action d (μ n) t
    rw [←hEq]
    rw [hAxes]
    change (1/2 : ℝ) ≤ Intrinsic.A (Reconstruction.fromSaddle A U V θ).1 (Reconstruction.fromSaddle A U V θ).2
    rw [hcoord]
    have hh := abs_le.mp hA
    linarith
  have hRegular := CanonicalSourceActionRotationC0.rotation_data hT hτ hd hflow hΩtr hΩ1 hΩTop
    (fun j => htr n hnN j) (h1 n hnN) (hc n hnN) (hμ n hnN) hChartP
  have hAC : AbsolutelyContinuousOnInterval Af 0 T := hRegular.1
  have hI : Integrable (fun t => |deriv Af t|) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    hRegular.2.2.2.2.1
  have hInitial : Af 0=1 := by
    have hData := HierarchySourceInitialMidpoint.initial_centers hT.le (Scales.a_pos q L n)
      hflow (fun j => htr n hnN j)
      (fun j => C+d • CenteredGeometry.configuration 1 U0 V0 θ0 0 j) hDisk
    have hhalf (a b : Plane) : (2*d)⁻¹ • ((C+d • a)-(C+d • b))=(a-b)/(2 : Plane) := by
      simp only [Complex.real_smul]
      push_cast
      field_simp [hd.ne']
      ring
    dsimp only [Af,SourceActionRotationC0.action]
    simp_rw [(hData _).2.2.2]
    rw [hhalf,hhalf]
    simp only [CenteredGeometry.configuration]
    rw [CenteredGeometry.points_positive_half_separation,CenteredGeometry.points_negative_half_separation]
    dsimp only [Reconstruction.fromSaddle]
    exact Reconstruction.intrinsic_A _ _ _ _ (by norm_num)
      (inverseRadius_pos _ _ (by norm_num))
  have hAE : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), |deriv Af t| ≤ K := by
    have hh : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), |deriv Af t| ≤ K :=
      (ae_restrict_mem measurableSet_Ioo).mono (fun t ht => hRate t ht)
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  refine ⟨hInitial,hAC,hI,hRate,?_⟩
  intro t ht
  have hSub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) T := by
    rw [uIcc_of_le ht.1,uIcc_of_le hT.le]
    exact Icc_subset_Icc le_rfl ht.2
  have hInt : (∫ z in 0..t, |deriv Af z|) ≤ K*t := by
    have hh := intervalIntegral.integral_mono_ae_restrict ht.1
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hI).mono_set hSub)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => K) volume 0 t)
      (hAE.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl)))
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm t K] using hh
  refine ⟨hInt,?_⟩
  rw [←hInitial]
  calc
    _ = |∫ z in 0..t, deriv Af z| := by rw [(hAC.mono hSub).integral_deriv_eq_sub]
    _ ≤ ∫ z in 0..t, |deriv Af z| := intervalIntegral.abs_integral_le_integral_abs ht.1
    _ ≤ K*t := hInt

end EulerLean.Patch.HierarchySourceActionIntegralC1
