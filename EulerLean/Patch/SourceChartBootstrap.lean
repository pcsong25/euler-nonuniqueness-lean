import EulerLean.Patch.HierarchySourceCurrentWeightedConcentrationC1
import EulerLean.Patch.BootstrapPatchQuantity

/-!
# Actual source-chart bootstrap bounds on the common original prefix

Printed pp.33--35, Proposition4.3. Raw canonical Euler/tag transport,
initial disks and actual stopped chart/core/macro/variance guards derive
the stable, action and all three offset estimates. The physical radius
and chart witnesses are derived for the same states. No desired rate,
concentration, phase path or rotation allowance is an ordinary input.
The weighted application below retains the original physical age.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceChartBootstrap
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1 SourceSaddleRateDifference
open HierarchySourceCurrentWeightedDefectC1
open scoped ENNReal Topology

/-- Conclusions for the literal physical action, stable observation and offset.
The three constants are fixed independently of scale, index and history. -/
def ShapeBounds (q L Cvar T : ℝ) (n : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) : Prop :=
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  SourceActionRotationC0.action d (μ n) 0 = 1 ∧
  AbsolutelyContinuousOnInterval (SourceActionRotationC0.action d (μ n)) 0 T ∧
  Integrable (fun t => |deriv (SourceActionRotationC0.action d (μ n)) t|)
    ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
  ∀ t ∈ Icc (0 : ℝ) T,
    |stable q L n μ t| ≤ HierarchySourceStableBoundC1.stableConstant Cvar *
      (τ * Scales.h L ^ Scales.beta q + (Scales.eta q L n)^2) ∧
    (∫ z in 0..t, |deriv (SourceActionRotationC0.action d (μ n)) z|) ≤
      HierarchySourceActionIntegralC1.actionConstant Cvar *
        (Scales.h L ^ Scales.beta q + (Scales.eta q L n)^2 / τ) * t ∧
    |SourceActionRotationC0.action d (μ n) t - 1| ≤
      HierarchySourceActionIntegralC1.actionConstant Cvar *
        (Scales.h L ^ Scales.beta q + (Scales.eta q L n)^2 / τ) * t ∧
    ‖HierarchySourceMidpointDynamicsC1.midpoint (μ n) t‖ ≤
      HierarchySourceMidpointScaleC1.offsetConstant Cvar * Scales.h L ^ (Scales.beta q + 2) *
        Scales.R L n ^ (1 + 7 * Scales.alpha q) ∧
    ‖HierarchySourceMidpointDynamicsC1.midpoint (μ n) t‖ / d ≤
      HierarchySourceMidpointScaleC1.offsetConstant Cvar * Scales.h L ^ (Scales.beta q + 1) *
        Scales.R L n ^ (5 * Scales.alpha q) ∧
    (‖HierarchySourceMidpointDynamicsC1.midpoint (μ n) t‖ / d)^2 / τ ≤
      HierarchySourceMidpointScaleC1.offsetConstant Cvar * Scales.h L ^ (3 * Scales.beta q) *
        Scales.R L n ^ (9 * Scales.alpha q)

theorem shape_bounds {T q L δ Cvar r : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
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
    (hVariance : ∀ t ∈ Icc (0 : ℝ) T, (∑ j, variance (μ n j t)) ≤ 4*Cvar*(Scales.a q L n)^2)
    (C : Plane) (Uinit θinit : ℝ) (hUinit : |Uinit| ≤ 1/16)
    (hDisk : ∀ i, μ₀ n i =ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (C+Scales.d q L n • CenteredGeometry.configuration 1 Uinit 0 θinit 0 i))
    (hBox : ∀ t ∈ Icc (0 : ℝ) T, axes q L n μ t ∈ SourceQuietChartClosure.sourceBox)
    (hSupp : ∀ s ∈ Icc (0 : ℝ) (T / Scales.tau q L n), ∀ j,
      ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.ball (centers (SourceNormalizationExteriorC1.components 0
          (Scales.tau q L n) (Scales.d q L n) (μ n)) j s) r →
        SourceNormalizationExteriorC1.components 0 (Scales.tau q L n)
          (Scales.d q L n) (μ n) j s x = 0) :
    ShapeBounds q L Cvar T n μ ∧ RawData q L r Cvar T n μ Ω := by
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let S := T / τ
  let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
  have hd : 0 < d := Scales.d_pos q L n
  have hτ : 0 < τ := Scales.tau_pos q L n
  have hS : 0 ≤ S := div_nonneg hT.le hτ.le
  obtain ⟨θ, hθ⟩ := SourceQuietChartPaths.exists_phase (axes q L n μ) (Icc (0 : ℝ) T) hBox
  let A := fun s => action q L n μ (time 0 τ s)
  let U := fun s => unstable q L n μ (time 0 τ s)
  let V := fun s => stable q L n μ (time 0 τ s)
  let Ξ := fun s => offset q L n μ (time 0 τ s)
  let Θ := fun s => θ (time 0 τ s)
  have hTime (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) : time 0 τ s ∈ Icc (0 : ℝ) T := by
    change 0 ≤ 0 + τ*s ∧ 0 + τ*s ≤ T
    constructor
    · simpa only [zero_add] using mul_nonneg hτ.le hs.1
    · have hh := (le_div_iff₀ hτ).mp hs.2
      simpa only [zero_add, mul_comm] using hh
  have hCoord (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) :
      |A s-1| ≤ 1/16 ∧ |U s| ≤ 1/16 ∧ |V s| ≤ 1/16 ∧ ‖Ξ s‖ ≤ 1/16 ∧
      CenteredChart.axesCLM (fun j => centers ν j s) =
        FullChartSmooth.inverseTuple ((A s,U s,V s),(Θ s,Ξ s)) := by
    exact hθ _ (hTime s hs)
  have hTopNow (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (j : Fin 4) : MemLp (μ n j t) ⊤ volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j)
      (hTop n hnN j) t ht).1
  have hCenters (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (j : Fin 4) :
      centers (μ n) j t ∈ Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n) := by
    have hp := ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr n hnN j t ht) (memLp_one_iff_integrable.mp (h1 n hnN j)) (hpos n hnN j)
    exact (SourceProbabilityCentroidBall.centroid_mem_closedBall
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j) (h1 n hnN j) t ht).1
      (hTopNow t ht j) hp.2.1 (hp.2.2.trans (hmass n hnN j))
      (mul_nonneg hδ.le (Scales.R_pos L n).le) (hcarrier t ht n hnN j)).2.2
  have hRadius (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (j : Fin 4) :
      ‖centers (μ n) j t - Vortex.centroid (centers (μ n) 0 t) (centers (μ n) 1 t)
        (centers (μ n) 2 t) (centers (μ n) 3 t)‖ ≤ 2*d := by
    obtain ⟨hA,hU,hV,hΞ,hchart⟩ := hθ t ht
    exact (SourceChartPhysicalRadiusC1.bound_at hd (fun j => μ n j t) (hTopNow t ht)
      (fun _ => Z t+(Scales.R L n : Plane)) (fun _ => δ*Scales.R L n)
      (hcarrier t ht n hnN) hA hU hV hΞ hchart).2 j
  have hStable := HierarchySourceStableBoundC1.bound hT hT1 hq hL hScale hδ hδmax hCvar hr hrmax
    hnN hMargin hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ Z hZ hcarrier
    hCenters hRadius hVariance C Uinit θinit hUinit hDisk hSupp A U V Θ Ξ
    (fun s hs => (hCoord s hs).1) (fun s hs => (hCoord s hs).2.1)
    (fun s hs => (hCoord s hs).2.2.1) (fun s hs => (hCoord s hs).2.2.2.1)
    (fun s hs => (hCoord s hs).2.2.2.2)
  have hAction := HierarchySourceActionIntegralC1.bound hT hT1 hq hL hScale hδ hδmax hCvar hr hrmax
    hnN hMargin hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ Z hZ hcarrier
    hCenters hRadius hVariance C Uinit 0 θinit hDisk hSupp
    (fun s hs => ⟨A s,U s,V s,Θ s,Ξ s,hCoord s hs⟩)
  have hMid := HierarchySourceMidpointScaleC1.bound hT hT1 hq hL hScale hδ hδmax hCvar hnN
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass (hc n hnN) (hμ n hnN)
    Z hcarrier hCenters hRadius hVariance C 1 Uinit 0 θinit hDisk
  have hchartP (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      CenteredChart.axesCLM (fun j => d⁻¹ • centers (μ n) j t) =
        FullChartSmooth.inverseTuple ((action q L n μ t,unstable q L n μ t,stable q L n μ t),
          (θ t,offset q L n μ t)) := by
    obtain ⟨hA,hU,hV,hΞ,hchart⟩ := hθ t ht
    have hm := SourceChartPhysicalRadiusC1.bound_at hd (fun j => μ n j t) (hTopNow t ht)
      (fun _ => Z t+(Scales.R L n : Plane)) (fun _ => δ*Scales.R L n)
      (hcarrier t ht n hnN) hA hU hV hΞ hchart
    have he : (fun j => d⁻¹ • centers (μ n) j t) =
        (fun j => center (CanonicalSpatialRescaling.density d 1 (μ n j t))) :=
      funext (fun j => (hm.1 j).2.2.symm)
    rw [he]
    exact hchart
  have hsep (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i j : Fin 4) (hij : j ≠ i) :
      (1/2:ℝ) ≤ ‖d⁻¹ • centers (μ n) i t-d⁻¹ • centers (μ n) j t‖ := by
    have hrec := OffsetErrors.configuration_reconstruction (fun j => d⁻¹ • centers (μ n) j t)
    have hi := congrFun hrec i
    have hj := congrFun hrec j
    rw [hchartP t ht] at hi hj
    have he : d⁻¹ • centers (μ n) i t-d⁻¹ • centers (μ n) j t =
        CenteredGeometry.configuration (action q L n μ t) (unstable q L n μ t) (stable q L n μ t)
          (θ t) (offset q L n μ t) i -
        CenteredGeometry.configuration (action q L n μ t) (unstable q L n μ t) (stable q L n μ t)
          (θ t) (offset q L n μ t) j := by
      rw [←hi,←hj]
      exact add_sub_add_left_eq_sub _ _ _
    rw [he]
    obtain ⟨hA,hU,hV,hΞ,_⟩ := hθ t ht
    exact (CenteredGeometry.source_box_geometry _ _ _ _ _ hA hU hV hΞ).2.2 i j hij.symm
  have hRaw := HierarchySourceDefectErrorBudgetC1.prefix_bounds hT hT1 hq hL hScale hδ hδmax
    hr hrmax hCvar hnN hMargin hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    hZ hcarrier hCenters (action q L n μ) (unstable q L n μ) (stable q L n μ) θ (offset q L n μ)
    (fun t ht => (hθ t ht).1) (fun t ht => (hθ t ht).2.1)
    (fun t ht => (hθ t ht).2.2.1) (fun t ht => (hθ t ht).2.2.2.1) hchartP hsep hRadius hVariance
    C Uinit 0 θinit hDisk hSupp
  refine ⟨?_,hRaw.1,hRaw.2.1,hRaw.2.2.1,hRaw.2.2.2.1,hRaw.2.2.2.2.1,?_⟩
  · refine ⟨hAction.1,hAction.2.1,hAction.2.2.1,?_⟩
    intro t ht
    have he : time 0 τ (t/τ) = t := by dsimp only [time]; field_simp; ring
    have hv := hStable.2.2.2.2.2.2.2.2.1 t ht
    change |stable q L n μ (time 0 τ (t/τ))| ≤ _ at hv
    rw [he] at hv
    exact ⟨hv,(hAction.2.2.2.2 t ht).1,(hAction.2.2.2.2 t ht).2,hMid t ht⟩
  · intro z hz
    exact (hRaw.2.2.2.2.2 z hz).2.2.2

private theorem quantity_at {T d η τ r C : ℝ} (hd : 0 < d) (hη : 0 < η) (hτ : 0 < τ)
    (μ : Fin 4 → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (hConc : HierarchySourceConcentrationC1.Concentration η r C (T/τ)
      (SourceNormalizationExteriorC1.components 0 τ d μ) u)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 4)
    (h1 : MemLp (μ i t) 1 volume) (hTop : MemLp (μ i t) ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i t x) (hmass : (∫ x, μ i t x) = 1)
    {b : Plane} {R : ℝ} (hcar : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall b R → μ i t x = 0) :
    BootstrapPatchQuantity.quantity d η (t/τ) (μ i t) ≤ C := by
  have hs : t/τ ∈ Icc (0 : ℝ) (T/τ) :=
    ⟨div_nonneg ht.1 hτ.le, (div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
  have he : time 0 τ (t/τ) = t := by dsimp only [time]; field_simp; ring
  obtain ⟨hv,hD,hsum,_,_,hm,hcarN,_,_⟩ := hConc.1 (t/τ) hs i
  change 0 ≤ variance (CanonicalSpatialRescaling.density d 1 (μ i (time 0 τ (t/τ)))) at hv
  change 0 ≤ deficit η (CanonicalSpatialRescaling.density d 1 (μ i (time 0 τ (t/τ)))) at hD
  change variance (CanonicalSpatialRescaling.density d 1 (μ i (time 0 τ (t/τ)))) +
    deficit η (CanonicalSpatialRescaling.density d 1 (μ i (time 0 τ (t/τ)))) ≤ C*η^2 at hsum
  simp only [he] at hv hD hsum
  simp only [ClusterCorrectedTransport.centers, SourceNormalizationExteriorC1.components, he] at hm hcarN
  exact (BootstrapPatchQuantity.of_normalized hd hη hs.1 h1 hTop hpos hmass hcar
    (by linarith only [hD,hsum]) (by linarith only [hv,hsum]) hm hcarN).2

private theorem initial_quantity {d η : ℝ} (hd : 0 < d) (hη : 0 < η) (hη1 : η ≤ 1)
    {μ : Plane → ℝ} (b : Plane)
    (he : μ =ᵐ[volume] InitialClusterEnergy.translatedDensity (d*η) b) :
    BootstrapPatchQuantity.quantity d η 0 μ ≤ 1 := by
  let g := InitialClusterEnergy.translatedDensity η (d⁻¹ • b)
  have hN : CanonicalSpatialRescaling.density d 1 μ =ᵐ[volume] g := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Plane) hd.ne').ae he] with x hx
    change d^2/1*μ (d • x) = g x
    rw [hx]
    simpa only [CanonicalSpatialRescaling.density,InitialClusterEnergy.translatedDensity,g,mul_div_cancel_left₀ _ hd.ne'] using
      congrFun (SourceNormalizedDiskRearrangement.density_translated_disk hd (mul_pos hd hη) b) x
  have hcenter : center (CanonicalSpatialRescaling.density d 1 μ) = center g :=
    integral_congr_ae (hN.mono fun x hx => congrArg (fun v : ℝ => v • x) hx)
  have hvar := VarianceConcentration.variance_deficit_congr hN η
  have hpoly := SupportComparisonBarrier.core_le_polynomialRadius hη hη1 (by norm_num : (0:ℝ)≤0)
  have hcar : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b (d*η) → μ x = 0 := by
    filter_upwards [he] with x hx hn
    rw [hx]
    exact InitialClusterEnergy.translatedDensity_zero_of_notMem (fun hi => hn (Metric.ball_subset_closedBall hi))
  have h1 : MemLp μ 1 volume := (memLp_congr_ae he).mpr (InitialClusterEnergy.memLp_translatedDensity (d*η) b 1)
  have hTop : MemLp μ ⊤ volume := (memLp_congr_ae he).mpr (InitialClusterEnergy.memLp_translatedDensity (d*η) b ⊤)
  have hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x := he.mono fun x hx =>
    hx.symm ▸ (InitialClusterEnergy.translatedDensity_nonneg_le (d*η) b x).1
  have hmass : (∫ x, μ x) = 1 := (integral_congr_ae he).trans
    (InitialClusterEnergy.integral_translatedDensity (mul_pos hd hη) b)
  have hm : BootstrapPatchQuantity.moment24 (CanonicalSpatialRescaling.density d 1 μ) = η^24/13 := by
    change (∫ x, CanonicalSpatialRescaling.density d 1 μ x * ‖x-center (CanonicalSpatialRescaling.density d 1 μ)‖^24) = _
    rw [hcenter]
    exact (integral_congr_ae (hN.mono fun x hx => congrArg (fun v : ℝ => v*‖x-center g‖^24) hx)).trans
      (TranslatedDiskInitialConcentration.moment_twenty_four hη (d⁻¹ • b)).2
  apply (BootstrapPatchQuantity.of_normalized hd hη (by norm_num : (0:ℝ)≤0) h1 hTop hpos hmass hcar ?_ ?_ ?_ ?_).2
  · rw [hvar.1,InitialClusterEnergy.variance_translatedDensity hη (d⁻¹ • b) |>.2]
    nlinarith only [sq_nonneg η]
  · rw [hvar.2,InitialClusterEnergy.deficit_translatedDensity]
    positivity
  · rw [hm]
    have hp := pow_le_pow_of_le_one hη.le hη1 (by norm_num : (8:ℕ)≤24)
    simp only [add_zero,mul_one,one_mul]
    nlinarith only [hp,pow_nonneg hη.le 8]
  · rw [hcenter, show center g = d⁻¹ • b from InitialClusterEnergy.center_translatedDensity hη _]
    filter_upwards [hN] with x hx hn
    rw [hx]
    apply InitialClusterEnergy.translatedDensity_zero_of_notMem
    intro hi
    exact hn (Metric.closedBall_subset_closedBall (by simpa only [one_mul] using hpoly)
      (Metric.ball_subset_closedBall hi))

private theorem defect_integral_lt {S r C : ℝ} (μ : Fin 4 → ℝ → Plane → ℝ)
    (V : ℝ → Plane → Plane) (O : ℝ → ℝ)
    (hWI : Integrable (fun v => (PrescribedExteriorTransport.sourceDefect strength μ V
      (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) O v : ℝ))
        ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hBI : Integrable (LiteralNormSourceSupport.budget r strength μ V O)
      ((volume : Measure ℝ).restrict (Icc 0 S)))
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) S)
    (hb : BddAbove (SourceRotationBudget.instantaneous r μ V O '' Icc (0 : ℝ) z))
    (hcap : SourceRotationBudget.total z r strength μ V O < C) :
    (∫ v in 0..z, (PrescribedExteriorTransport.sourceDefect strength μ V
      (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) O v : ℝ)) < C := by
  have hSub : Icc (0 : ℝ) z ⊆ Icc (0 : ℝ) S := Icc_subset_Icc le_rfl hz.2
  have hWI' := (intervalIntegrable_iff_integrableOn_Icc_of_le hz.1).mpr
    ((show IntegrableOn _ (Icc 0 S) (volume:Measure ℝ) from hWI).mono_set hSub)
  have hBI' := (intervalIntegrable_iff_integrableOn_Icc_of_le hz.1).mpr
    ((show IntegrableOn _ (Icc 0 S) (volume:Measure ℝ) from hBI).mono_set hSub)
  have hDom (v : ℝ) : (PrescribedExteriorTransport.sourceDefect strength μ V
      (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) O v : ℝ) ≤
        LiteralNormSourceSupport.budget r strength μ V O v := by
    obtain ⟨hA,hB,hH⟩ := SourceExteriorNormIdentification.norms_nonneg (2*r) strength (centers μ) V v
    change _ ≤ _+_+_+_+_+_
    linarith only [hA,hB,hH,sq_nonneg (SourceExteriorNormIdentification.hessianNorm (2*r) (centers μ) V v),abs_nonneg (deriv O v)]
  have hLe := intervalIntegral.integral_mono_ae_restrict hz.1 hWI' hBI' (Eventually.of_forall hDom)
  have hSup0 : 0 ≤ sSup (SourceRotationBudget.instantaneous r μ V O '' Icc (0 : ℝ) z) :=
    (add_nonneg (abs_nonneg (O 0)) ENNReal.toReal_nonneg).trans
      (le_csSup hb (mem_image_of_mem _ ⟨le_rfl,hz.1⟩))
  have hTotal : (∫ v in 0..z, LiteralNormSourceSupport.budget r strength μ V O v) ≤
      SourceRotationBudget.total z r strength μ V O := by
    change _ ≤ sSup (SourceRotationBudget.instantaneous r μ V O '' Icc (0 : ℝ) z) + _
    linarith only [hSup0]
  exact (hLe.trans hTotal).trans_lt hcap

/-- Quiet conclusions at the same constants and scale as the current history. -/
def QuietBounds (q L r C Cvar C0 T : ℝ) (n : ℕ)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (Ω : ℝ → Plane → ℝ) : Prop :=
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let S := T/τ
  let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let un := velocity 0 τ d (fun t => canonicalVelocity (Ω t))
  let Vn := ClusterVarianceDynamics.exteriorField strength ν un
  let O := fun v => τ*SourceActionRotationC0.rotation τ d (μ n) (time 0 τ v)
  let W := fun v => (PrescribedExteriorTransport.sourceDefect strength ν Vn
    (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) O v : ℝ)
  HierarchySourceConcentrationC1.Concentration (Scales.eta q L n) r C S ν un ∧
  RawData q L r Cvar T n μ Ω ∧ ShapeBounds q L Cvar T n μ ∧
  (∀ t ∈ Icc (0 : ℝ) T, ∀ i,
    BootstrapPatchQuantity.quantity d (Scales.eta q L n) (t/τ) (μ n i t) ≤ C) ∧
  AbsolutelyContinuousOnInterval O 0 S ∧
  Integrable (LiteralNormSourceSupport.budget r strength ν Vn O)
    ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
  (∀ z ∈ Icc (0 : ℝ) S,
    BddAbove (SourceRotationBudget.instantaneous r ν Vn O '' Icc (0 : ℝ) z) ∧
    SourceRotationBudget.total z r strength ν Vn O < C0 ∧
    ExtendedSourceRotationBudget.total z r strength ν Vn O < ENNReal.ofReal C0) ∧
  (∀ z ∈ Icc (0 : ℝ) S, (∫ v in 0..z, W v) < C0)

/-- Actual full-age conclusions, obtained below from ordinary stopped data.
`tin` only locates the event; all concentration and defect costs start at physical zero. -/
def CurrentBounds (q L r C Cvar Cpaper c tin S ent cw CW hStar B : ℝ) (n : ℕ)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (Ω : ℝ → Plane → ℝ) : Prop :=
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let T := tin + τ*S
  let Sf := T/τ
  let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let un := velocity 0 τ d (fun t => canonicalVelocity (Ω t))
  let Vn := ClusterVarianceDynamics.exteriorField strength ν un
  let O := fun v => τ*SourceActionRotationC0.rotation τ d (μ n) (time 0 τ v)
  let W := fun v => (PrescribedExteriorTransport.sourceDefect strength ν Vn
    (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) O v : ℝ)
  RawData q L r Cvar T n μ Ω ∧
  HierarchySourceCurrentWeightedTotalBudgetC1.BudgetData q L r Cvar c tin S ent cw CW hStar
    (B*Scales.ReferenceBox.width q L n) n μ Ω ∧
  HierarchySourceCurrentWeightedAllowanceC1.AllowanceData q L r Cpaper tin S B n μ Ω ∧
  (∀ z ∈ Icc (0 : ℝ) Sf, (∫ v in 0..z, W v) < Cpaper) ∧
  (0 < T → HierarchySourceConcentrationC1.Concentration (Scales.eta q L n) r C Sf ν un ∧
    ShapeBounds q L Cvar T n μ) ∧
  (∀ t ∈ Icc (0 : ℝ) T, ∀ i,
    BootstrapPatchQuantity.quantity d (Scales.eta q L n) (t/τ) (μ n i t) ≤ C)

/-- One technical concentration choice before Cvar/reference width, and one
cofinal scale before every finite cutoff and actual history. Quiet and active
triggered results concern the same stopped prefixes as their raw guards.
The active event clock does not restart concentration or rotation costs. -/
theorem exists_constants {q Cfr hStar sEnt CW cw : ℝ} (hq : 3≤q)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar) (hEnt:0≤sEnt) (hCW:0<CW) (hcw:0<cw)
    (c epsMargin δ r : ℝ) (hcsep : 0<c) (hcsepmax : c≤1/2)
    (hEpsMargin : 0<epsMargin) (hδ : 0<δ) (hδmax : δ≤1/64)
    (hr : 0<r) (hrmax : r≤1/32) (degrees : Finset ℕ) :
    let Cpaper := HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    ∃ η₀ > 0, η₀ < 1 ∧ ∃ C ≥ 1,
    let Cvar := 2*C
    let BRef := HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∀ Lbase : ℝ, ∃ L : ℝ, Lbase ≤ L ∧ Real.log 8 ≤ L ∧
      Real.log 2 ≤ 3*Scales.alpha q*L ∧
      (∀ n : ℕ, 0 < Scales.eta q L n ∧ Scales.eta q L n < η₀ ∧ Scales.eta q L n < 1) ∧
      (∀ n : ℕ, 4*(Scales.d q L n*r) < δ*Scales.R L n) ∧
      (∀ {T : ℝ} (_hT : 0<T) (_hT1 : T≤1)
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
    (∀ s ∈ Icc (0 : ℝ) S, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
    (∀ t ∈ Icc (0 : ℝ) T, axes q L n μ t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0 : ℝ) T, |unstable q L n μ t| ≤ BRef*Scales.ReferenceBox.width q L n) →
    QuietBounds q L r C Cvar
      (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 lambda) T n μ Ω) ∧
    ∀{H tin S:ℝ} (_hH:0<H) (_hH1:H≤1) {n N:ℕ} (_hnN:n≤N)
    (_htin:0≤tin) (_hS:0≤S) (_hEnd:tin+Scales.tau q L n*S≤H)
    (_hPreClock:tin/Scales.tau q L n≤1)
    (Ω:Fin 2→ℝ→Plane→ℝ) (Ω0:Fin 2→Plane→ℝ) (X Y:Fin 2→ℝ→Plane→Plane)
    (_hflow:∀κ,Flow.IsInvertibleRegularLagrangianFlowOn H (fun t=>canonicalVelocity (Ω κ t)) (X κ) (Y κ))
    (_hΩtr:∀κ,Flow.ExactTransportOn H (Ω κ) (Ω0 κ) (X κ))
    (_hΩ1:∀κ,MemLp (Ω0 κ) 1 volume) (_hΩTop:∀κ,MemLp (Ω0 κ) ⊤ volume)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ0:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (_htr:∀κ,∀k≤N,∀i,Flow.ExactTransportOn H (μ κ k i) (μ0 κ k i) (X κ))
    (_hInit:∀κ,Ω0 κ=ᵐ[volume] HierarchyVelocitySplitting.density q L N strength (μ0 κ))
    (_h1:∀κ,∀k≤N,∀i,MemLp (μ0 κ k i) 1 volume)
    (_hTop:∀κ,∀k≤N,∀i,MemLp (μ0 κ k i) ⊤ volume)
    (_hpos:∀κ,∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),0≤μ0 κ k i x)
    (_hmass:∀κ,∀k≤N,∀i,(∫x:Plane,μ0 κ k i x)=1)
    (_hc:∀κ,∀k≤N,∀i,HasCompactSupport (μ0 κ k i))
    (_hμ:∀κ,∀k≤N,∀i,AEStronglyMeasurable (Function.uncurry (μ κ k i))
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane))),
    let b:=BRef*Scales.ReferenceBox.width q L n
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let Tend:=tin+τ*S
    let Sfull:=Tend/τ
    let Z:=fun κ=>TransportedCanonicalReference.reference H (Ω κ)
    let νfull:=fun κ=>SourceNormalizationExteriorC1.components 0 τ d (μ κ n)
    let Ae:=fun κ s=>action q L n (μ κ) (time tin τ s)
    let Ue:=fun κ s=>unstable q L n (μ κ) (time tin τ s)
    let Ve:=fun κ s=>stable q L n (μ κ) (time tin τ s)
    let Δ:=fun s=>Ue 1 s-Ue 0 s
    let a:=fun s=>effectiveRate (Ae 1 s,Ue 1 s,Ve 1 s) (Ae 0 s,Ue 0 s,Ve 0 s)
    (∀κ,∀t∈Icc (0:ℝ) Tend,∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z κ t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ κ k i t x=0)→
    (∀t∈Ioo (0:ℝ) Tend,∀k∈(Finset.range (N+1)).erase n,∀l:Fin 4,
      ∀ᵐy∂(volume:Measure Plane),μ 1 k l t y≠0→∀i∈Finset.univ.erase l,
        ∀ᵐx∂(volume:Measure Plane),μ 1 k i t x≠0→c*Scales.d q L k≤‖y-x‖)→
    (∀κ,∀t∈Icc (0:ℝ) Tend,axes q L n (μ κ) t∈SourceQuietChartClosure.sourceBox)→
    (∀κ,∀v∈Icc (0:ℝ) Sfull,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.ball (centers (νfull κ) i v) r→νfull κ i v x=0)→
    (∀t∈Icc (0:ℝ) Tend,(∑i,variance (μ 1 n i t))≤4*Cvar*(Scales.a q L n)^2)→
    ∀Cinit:Plane,∀Uinit θinit:ℝ,|Uinit|≤1/16→
    (∀i,μ0 1 n i=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (Cinit+d • CenteredGeometry.configuration 1 Uinit 0 θinit 0 i))→
    ∀ε:ℝ,0<ε→
    (∀s∈Icc (0:ℝ) S,|Ue 0 s|≤b)→
    (∀s∈Icc (0:ℝ) S,s≤sEnt→|Δ s|≤2*hStar)→
    (∀s∈Icc sEnt S,(cw/2)*ε≤CurrentWeightedDifferenceIntegral.weight a s*Δ s ∧
      CurrentWeightedDifferenceIntegral.weight a s*Δ s≤2*CW*ε)→
    (sEnt≤S→Δ S≤hStar)→
    CurrentBounds q L r C Cvar Cpaper c tin S sEnt cw CW hStar BRef n (μ 1) (Ω 1) := by
  dsimp only
  obtain ⟨η₀,hη₀,hη01,C,hC,hTechnical,Cr,hCr,Ccoef,hCcoef,hAll⟩ :=
    HierarchySourceCurrentWeightedConcentrationC1.exists_constants hq hCfr hStar0 hEnt hCW hcw
      c epsMargin δ r hcsep hcsepmax hEpsMargin hδ hδmax hr hrmax degrees
  refine ⟨η₀,hη₀,hη01,C,hC,?_⟩
  intro Lbase
  obtain ⟨L,hLower,hL,hScale,hEta,hMargin,hMargins,hVarianceMargin,hDistance,hSchedule,
    hRefBox,hStatic,hMacro,hQuiet,hErr,hRem,hRefSmall,hCurrent⟩ := hAll Lbase
  refine ⟨L,hLower,hL,hScale,hEta,hMargin,?_,?_⟩
  · intro T hT hT1 n N hnN Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop
      μ μ0 htr hInit h1 hTop hpos hmass hc hμ
    let Cvar := 2*C
    let BRef := HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let S := T/τ
    let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
    let un := velocity 0 τ d (fun t => canonicalVelocity (Ω t))
    let Vn := ClusterVarianceDynamics.exteriorField strength ν un
    let O := fun v => τ*SourceActionRotationC0.rotation τ d (μ n) (time 0 τ v)
    let Z := TransportedCanonicalReference.reference T Ω
    intro hcarrier hSame hVariance Uinit θinit hUinit hDisk hSupp hBox hRef
    have hd : 0 < d := Scales.d_pos q L n
    have hτ : 0 < τ := Scales.tau_pos q L n
    have hTime (v : ℝ) (hv : v ∈ Icc (0 : ℝ) S) : time 0 τ v ∈ Icc (0 : ℝ) T := by
      change 0 ≤ 0+τ*v ∧ 0+τ*v ≤ T
      exact ⟨by simpa only [zero_add] using mul_nonneg hτ.le hv.1,
        by simpa only [zero_add,mul_comm] using (le_div_iff₀ hτ).mp hv.2⟩
    obtain ⟨θ,hθ⟩ := SourceQuietChartPaths.exists_phase (axes q L n μ) (Icc (0 : ℝ) T) hBox
    let A := fun v => action q L n μ (time 0 τ v)
    let U := fun v => unstable q L n μ (time 0 τ v)
    let V := fun v => stable q L n μ (time 0 τ v)
    let Ξ := fun v => offset q L n μ (time 0 τ v)
    let Θ := fun v => θ (time 0 τ v)
    have hCoord (v : ℝ) (hv : v ∈ Icc (0 : ℝ) S) :
        |A v-1|≤1/16 ∧ |U v|≤1/16 ∧ |V v|≤1/16 ∧ ‖Ξ v‖≤1/16 ∧
        CenteredChart.axesCLM (fun j => centers ν j v) =
          FullChartSmooth.inverseTuple ((A v,U v,V v),(Θ v,Ξ v)) := hθ _ (hTime v hv)
    have hOld := hQuiet hT hT1 hnN hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hpos hmass hc hμ
      hcarrier hSame hVariance Uinit θinit hUinit hDisk hSupp A U V Θ Ξ
      (fun v hv => (hCoord v hv).1) (fun v hv => hRef _ (hTime v hv))
      (fun v hv => (hCoord v hv).2.2.1) (fun v hv => (hCoord v hv).2.2.2.1)
      (fun v hv => (hCoord v hv).2.2.2.2)
    rcases hOld with ⟨hO,hBI,hTotals,hConc,hAAC,hUAC,hVAC,hImprove,hPhysical⟩
    have hZ : ContDiff ℝ 1 Z :=
      (TransportedCanonicalReference.bounds (M := (eLpNorm Ω0 1 volume).toReal+
        (eLpNorm Ω0 (ENNReal.ofReal q) volume).toReal) hT (by linarith only [hq])
        hflow hΩtr hΩ1 hΩTop le_rfl).1
    have hVar : ∀ t ∈ Icc (0:ℝ) T, (∑ j,variance (μ n j t)) ≤ 4*Cvar*(Scales.a q L n)^2 := by
      intro t ht
      calc
        _ ≤ 8*C*(Scales.a q L n)^2 := hVariance t ht
        _ = _ := by dsimp only [Cvar]; ring
    have hShape := shape_bounds (Cvar:=Cvar) hT hT1 hq hL hScale hδ hδmax
      (by dsimp only [Cvar]; linarith only [hC]) hr (hrmax.trans (by norm_num : (1/32:ℝ)≤1/16))
      hnN (hMargin n) hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hpos hmass hc hμ
      Z hZ.continuous.continuousOn hcarrier hVar (Scales.R L n:Plane) Uinit θinit hUinit hDisk hBox hSupp
    refine ⟨hConc,hShape.2,hShape.1,?_,hO,hBI,hTotals,?_⟩
    · intro t ht i
      have hp := ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
        (htr n hnN i t ht) (memLp_one_iff_integrable.mp (h1 n hnN i)) (hpos n hnN i)
      exact quantity_at hd (hEta n).1 hτ (μ n) un hConc ht i
        (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN i) (h1 n hnN i) t ht).1
        (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN i) (hTop n hnN i) t ht).1
        hp.2.1 (hp.2.2.trans (hmass n hnN i)) (hcarrier t ht n hnN i)
    · intro z hz
      exact defect_integral_lt ν Vn O hShape.2.1 hBI hz (hTotals z hz).1 (hTotals z hz).2.1
  · intro H tin S hH hH1 n N hnN htin hS hEnd hPreClock Ω Ω0 X Y
      hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hpos hmass hc hμ
    let Cvar := 2*C
    let BRef := HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let T := tin+τ*S
    let Sf := T/τ
    let ν := SourceNormalizationExteriorC1.components 0 τ d (μ 1 n)
    let un := velocity 0 τ d (fun t => canonicalVelocity (Ω 1 t))
    let Vn := ClusterVarianceDynamics.exteriorField strength ν un
    let O := fun v => τ*SourceActionRotationC0.rotation τ d (μ 1 n) (time 0 τ v)
    let W := fun v => (PrescribedExteriorTransport.sourceDefect strength ν Vn
      (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) O v : ℝ)
    let Z := TransportedCanonicalReference.reference H (Ω 1)
    intro hcarrier hSame hBox hSupp hVariance Cinit Uinit θinit hUinit hDisk
      eps hEps hRef hEntrance hWeighted hTerminal
    have hOld := hCurrent hH hH1 hnN htin hS hEnd hPreClock Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop
      μ μ0 htr hInit h1 hTop hpos hmass hc hμ hcarrier hSame hBox hSupp hVariance
      Cinit Uinit θinit hUinit hDisk eps hEps hRef hEntrance hWeighted hTerminal
    rcases hOld with ⟨⟨⟨hCore,hBudget⟩,hAllowance⟩,hConcGiven⟩
    rcases hCore with ⟨hAC,hDeltaAC,hCoeffC,hCoeffI,hLowerCoeff,hRate,hUI,hEarly,hLate,hSplit,hPre,hClock,hRaw,hDefect⟩
    have hd : 0 < d := Scales.d_pos q L n
    have hτ : 0 < τ := Scales.tau_pos q L n
    have hT0 : 0 ≤ T := add_nonneg htin (mul_nonneg hτ.le hS)
    have hSf : 0 ≤ Sf := div_nonneg hT0 hτ.le
    refine ⟨hRaw,hBudget,hAllowance,?_,?_,?_⟩
    · intro z hz
      exact defect_integral_lt ν Vn O hRaw.1 hBudget.2.1 hz
        (hBudget.2.2 z hz).1 (hAllowance.2.2 z hz).1
    · intro hT
      have hConc := hConcGiven hT
      have hf := (hflow 1).restrict hT0 hEnd
      have htrT (k : ℕ) (hk : k ≤ N) (i : Fin 4) := (htr 1 k hk i).restrict hEnd
      have hμT (k : ℕ) (hk : k ≤ N) (i : Fin 4) :=
        IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hμ 1 k hk i) hEnd
      have hZ : ContDiff ℝ 1 Z :=
        (TransportedCanonicalReference.bounds (M := (eLpNorm (Ω0 1) 1 volume).toReal+
          (eLpNorm (Ω0 1) (ENNReal.ofReal q) volume).toReal) hH (by linarith only [hq])
          (hflow 1) (hΩtr 1) (hΩ1 1) (hΩTop 1) le_rfl).1
      have hShape := shape_bounds (Cvar:=Cvar) hT (hEnd.trans hH1) hq hL hScale hδ hδmax
        (by linarith only [hC]) hr (hrmax.trans (by norm_num : (1/32:ℝ)≤1/16))
        hnN (hMargin n) hf ((hΩtr 1).restrict hEnd) (hΩ1 1) (hΩTop 1) (μ 1) (μ0 1)
        htrT (hInit 1) (h1 1) (hTop 1) (hpos 1) (hmass 1) (hc 1) hμT Z hZ.continuous.continuousOn
        (hcarrier 1) hVariance Cinit Uinit θinit hUinit hDisk (hBox 1) (hSupp 1)
      exact ⟨hConc,hShape.1⟩
    · intro t ht i
      by_cases hT : 0 < T
      · have hConc := hConcGiven hT
        have htH : t ∈ Icc (0 : ℝ) H := ⟨ht.1,ht.2.trans hEnd⟩
        have hp := ActiveTransportTransfer.properties_of_original_transport ((hflow 1).inverse_at t htH)
          (htr 1 n hnN i t htH) (memLp_one_iff_integrable.mp (h1 1 n hnN i)) (hpos 1 n hnN i)
        exact quantity_at hd (hEta n).1 hτ (μ 1 n) un hConc ht i
          (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow 1) (htr 1 n hnN i) (h1 1 n hnN i) t htH).1
          (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow 1) (htr 1 n hnN i) (hTop 1 n hnN i) t htH).1
          hp.2.1 (hp.2.2.trans (hmass 1 n hnN i)) (hcarrier 1 t ht n hnN i)
      · have heT : T = 0 := le_antisymm (le_of_not_gt hT) hT0
        have ht0 : t = 0 := le_antisymm (ht.2.trans_eq heT) ht.1
        subst t
        have hi := (HierarchySourceInitialMidpoint.initial_centers hH.le (Scales.a_pos q L n)
          (hflow 1) (htr 1 n hnN) (fun i => Cinit+d • CenteredGeometry.configuration 1 Uinit 0 θinit 0 i) hDisk i).1
        have ha : Scales.a q L n = d*Scales.eta q L n := rfl
        rw [ha] at hi
        simpa only [zero_div] using
          (initial_quantity hd (hEta n).1 (hEta n).2.2.le _ hi).trans hC

end EulerLean.Patch.SourceChartBootstrap
