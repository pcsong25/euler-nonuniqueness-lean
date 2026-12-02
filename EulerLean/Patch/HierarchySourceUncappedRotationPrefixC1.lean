import EulerLean.Patch.HierarchySourceUncappedRotationRateC1
import EulerLean.Patch.SourceShapePathRegularity
import EulerLean.Patch.IntervalSignedVarianceTransport

/-!
Actual native-prefix action/rotation and variance regularity.
Only the original transport data and a genuine action lower bound on the
contained native prefix [0,S] are used. No chart outside its physical
image, incoming derivative/AC/L1, variance cap or budget is assumed.
The physical rotation and all densities retain the original affine clock.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceUncappedRotationPrefixC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex ConfigurationField
open scoped ENNReal Topology

theorem prefix_regularity {T q L δ S : ℝ} (hT : 0 < T) (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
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
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) :
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
    let y := fun z j => centers ν j z
    let A := fun z => Intrinsic.A (CenteredChart.axesCLM (y z)).1.1 (CenteredChart.axesCLM (y z)).1.2
    let O := fun z => τ*SourceActionRotationC0.rotation τ d (μ n) (time tin τ z)
    let I := fun z => ∑ i, CorrectedEnergyStatic.variance (ν i z)
    (∀ z∈Icc (0 : ℝ) S, (1/2 : ℝ)≤A z) →
    (∀ i, AbsolutelyContinuousOnInterval (fun z=>y z i) 0 S) ∧
    AbsolutelyContinuousOnInterval (fun z=>CenteredChart.axesCLM (y z)) 0 S ∧
    AbsolutelyContinuousOnInterval A 0 S ∧ AbsolutelyContinuousOnInterval O 0 S ∧
    Integrable (fun z=>|deriv O z|) ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
    ContinuousOn I (Icc (0 : ℝ) S) ∧
    ∀ z∈Icc (0 : ℝ) S, O z=-(A z)⁻¹ ∧ |O z|≤2 ∧
      (∀ i, Integrable (fun x : Plane=>μ n i (time tin τ z) x • x) volume ∧
        Integrable (fun x : Plane=>ν i z x • x) volume ∧
        centers ν i z=d⁻¹ • centers (μ n) i (time tin τ z) ∧
        Integrable (fun x : Plane=>μ n i (time tin τ z) x*‖x-centers (μ n) i (time tin τ z)‖^2) volume ∧
        Integrable (fun x : Plane=>ν i z x*‖x-centers ν i z‖^2) volume ∧
        CorrectedEnergyStatic.variance (ν i z)=(d⁻¹)^2*CorrectedEnergyStatic.variance (μ n i (time tin τ z)) ∧
        0≤CorrectedEnergyStatic.variance (μ n i (time tin τ z)) ∧
        0≤CorrectedEnergyStatic.variance (ν i z)) ∧
      I z=(d⁻¹)^2*(∑ i,CorrectedEnergyStatic.variance (μ n i (time tin τ z))) ∧
      I z=(Scales.eta q L n)^2*((∑ i,CorrectedEnergyStatic.variance (μ n i (time tin τ z)))/(Scales.a q L n)^2) := by
  dsimp only
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let y := fun z j => centers ν j z
  let A := fun z => Intrinsic.A (CenteredChart.axesCLM (y z)).1.1 (CenteredChart.axesCLM (y z)).1.2
  let O := fun z => τ*SourceActionRotationC0.rotation τ d (μ n) (time tin τ z)
  let I := fun z => ∑ i, CorrectedEnergyStatic.variance (ν i z)
  have hd : 0<d := Scales.d_pos q L n
  have hτ : 0<τ := Scales.tau_pos q L n
  intro hLower
  have hCentroid (i : Fin 4) := SourceNormalizedCentroidC1.source_data hT hd hτ hS htin hEnd
    hflow hΩtr hΩ1 hΩTop (htr n hnN i) (h1 n hnN i) (hTop n hnN i) (hc n hnN i) (hμ n hnN i)
  have hyAC (i : Fin 4) : AbsolutelyContinuousOnInterval (fun z=>y z i) 0 S := (hCentroid i).1
  have hAxesAC := SourceShapePathRegularity.axes_ac hyAC
  have hPhi : ContDiff ℝ 1 (fun p : FullChartSmooth.AxesOffset=>Intrinsic.A p.1.1 p.1.2) := by
    have hz : ContDiff ℝ 1 (fun p : FullChartSmooth.AxesOffset=>‖p.1.1‖^2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_fst.fst)
    have hw : ContDiff ℝ 1 (fun p : FullChartSmooth.AxesOffset=>‖p.1.2‖^2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_fst.snd)
    simpa only [Intrinsic.A,Complex.normSq_eq_norm_sq] using! hz.sub hw
  have hAAC : AbsolutelyContinuousOnInterval A 0 S :=
    LocalACScalarComposition.comp_contDiffOn (γ:=fun z=>CenteredChart.axesCLM (y z))
      (φ:=fun p : FullChartSmooth.AxesOffset=>Intrinsic.A p.1.1 p.1.2) (U:=univ)
      hAxesAC isOpen_univ hPhi.contDiffOn (fun _ _=>mem_univ _)
  have hActionEq (z : ℝ) (hz : z∈Icc (0 : ℝ) S) :
      A z=SourceActionRotationC0.action d (μ n) (time tin τ z) := by
    have hC (i : Fin 4) : centers ν i z=d⁻¹ • centers (μ n) i (time tin τ z) :=
      ((hCentroid i).2.2.1 z hz).2.2
    have hhalf (a b : Plane) : (d⁻¹ • a-d⁻¹ • b)/(2 : Plane)=(2*d)⁻¹ • (a-b) := by
      simp only [Complex.real_smul,div_eq_mul_inv]
      push_cast
      simp only [mul_inv_rev]
      ring
    change Intrinsic.A ((centers ν 0 z-centers ν 1 z)/(2 : Plane))
      ((centers ν 2 z-centers ν 3 z)/(2 : Plane))=_
    simp_rw [hC]
    exact congrArg₂ Intrinsic.A (hhalf _ _) (hhalf _ _)
  have hOEq (z : ℝ) (hz : z∈Icc (0 : ℝ) S) : O z=-(A z)⁻¹ := by
    change τ*(-(τ*SourceActionRotationC0.action d (μ n) (time tin τ z))⁻¹)=-(A z)⁻¹
    rw [←hActionEq z hz,mul_inv,mul_neg,←mul_assoc,mul_inv_cancel₀ hτ.ne',one_mul]
  have hInvC : ContDiffOn ℝ 1 (fun z : ℝ=>-z⁻¹) (Ioi 0) := by
    intro z hz
    exact (contDiffAt_id.inv (ne_of_gt hz)).neg.contDiffWithinAt
  have hImage : MapsTo A (uIcc (0 : ℝ) S) (Ioi 0) := by
    intro z hz
    have hzC : z∈Icc (0 : ℝ) S := by simpa only [uIcc_of_le hS] using hz
    exact lt_of_lt_of_le (by norm_num) (hLower z hzC)
  have hNegAC := LocalACScalarComposition.comp_contDiffOn (γ:=A) (φ:=fun z : ℝ=>-z⁻¹)
    (U:=Ioi 0) hAAC isOpen_Ioi hInvC hImage
  have hOAC : AbsolutelyContinuousOnInterval O 0 S :=
    TransportMoment.absolutelyContinuousOnInterval_congr hNegAC (fun z hz=>
      (hOEq z (by simpa only [uIcc_of_le hS] using hz)).symm)
  have hOI : Integrable (fun z=>|deriv O z|) ((volume : Measure ℝ).restrict (Icc 0 S)) := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp
    simpa only [Real.norm_eq_abs] using hOAC.intervalIntegrable_deriv.norm
  have hTime (z : ℝ) (hz : z∈Icc (0 : ℝ) S) : time tin τ z∈Icc (0 : ℝ) T := by
    dsimp only [time]
    exact ⟨add_nonneg htin (mul_nonneg hτ.le hz.1),
      by linarith only [mul_le_mul_of_nonneg_left hz.2 hτ.le,hEnd]⟩
  have hTotal := TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) hT.le
    (fun _=>(1 : ℝ)) (μ:=fun _=>Ω) (μ₀:=fun _=>Ω₀) hflow
    (fun _=>hΩtr) (fun _=>hΩ1) (fun _=>hΩTop)
  have he : ClusterVarianceDynamics.clusterVorticity (fun _ : Unit=>(1 : ℝ)) (fun _=>Ω)=Ω := by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [he] at hTotal
  obtain ⟨huC,U,hU,_,_,_,_,_,hspeed,_⟩ := hTotal
  have huASM : AEStronglyMeasurable (Function.uncurry (fun t=>canonicalVelocity (Ω t)))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
    simpa only [←Measure.prod_restrict,Measure.restrict_univ,Function.uncurry] using!
      huC.aestronglyMeasurable (μ:=(volume : Measure ℝ).prod (volume : Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  have hVarPhys := IntervalSignedVarianceTransport.component_transport hT strength (μ n) (μ₀ n)
    hflow (htr n hnN) (h1 n hnN) (hTop n hnN) (hmass n hnN) (hc n hnN) (hμ n hnN)
    huASM hU hspeed
  have hVarAC : AbsolutelyContinuousOnInterval (fun t=>∑ i,CorrectedEnergyStatic.variance (μ n i t)) 0 T :=
    IntervalClusterEnergy.ac_finset_sum Finset.univ
      (fun i t=>CorrectedEnergyStatic.variance (μ n i t)) (fun i _=>(hVarPhys i).2.1)
  have hMoment (z : ℝ) (hz : z∈Icc (0 : ℝ) S) (i : Fin 4) :
      Integrable (fun x : Plane=>μ n i (time tin τ z) x • x) volume ∧
        Integrable (fun x : Plane=>ν i z x • x) volume ∧
        centers ν i z=d⁻¹ • centers (μ n) i (time tin τ z) ∧
        Integrable (fun x : Plane=>μ n i (time tin τ z) x*‖x-centers (μ n) i (time tin τ z)‖^2) volume ∧
        Integrable (fun x : Plane=>ν i z x*‖x-centers ν i z‖^2) volume ∧
        CorrectedEnergyStatic.variance (ν i z)=(d⁻¹)^2*CorrectedEnergyStatic.variance (μ n i (time tin τ z)) ∧
        0≤CorrectedEnergyStatic.variance (μ n i (time tin τ z)) ∧
        0≤CorrectedEnergyStatic.variance (ν i z) := by
    have hFirst := (hCentroid i).2.2.1 z hz
    have hSq := ((hVarPhys i).2.2.2 (time tin τ z) (hTime z hz)).1
    have hNormalized := SpatialDensityMoments.variance hd hFirst.1 hSq
    have hPos := (ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at _ (hTime z hz))
      (htr n hnN i _ (hTime z hz)) (memLp_one_iff_integrable.mp (h1 n hnN i)) (hpos n hnN i)).2.1
    have hVarPos : 0≤CorrectedEnergyStatic.variance (μ n i (time tin τ z)) :=
      integral_nonneg_of_ae (hPos.mono (fun x hx=>mul_nonneg hx (sq_nonneg _)))
    have hVarEq : CorrectedEnergyStatic.variance (ν i z)=
        (d⁻¹)^2*CorrectedEnergyStatic.variance (μ n i (time tin τ z)) := hNormalized.2
    refine ⟨hFirst.1,hFirst.2.1,hFirst.2.2,hSq,hNormalized.1,hVarEq,hVarPos,?_⟩
    rw [hVarEq]
    exact mul_nonneg (sq_nonneg _) hVarPos
  have hSumEq (z : ℝ) (hz : z∈Icc (0 : ℝ) S) :
      I z=(d⁻¹)^2*(∑ i,CorrectedEnergyStatic.variance (μ n i (time tin τ z))) := by
    dsimp only [I]
    simp_rw [(hMoment z hz _).2.2.2.2.2.1]
    rw [Finset.mul_sum]
  have hTimeC : Continuous (time tin τ) := by unfold time;fun_prop
  have hIC : ContinuousOn I (Icc (0 : ℝ) S) :=
    (((hVarAC.continuousOn.mono Icc_subset_uIcc).comp hTimeC.continuousOn hTime).const_mul ((d⁻¹)^2)).congr hSumEq
  refine ⟨hyAC,hAxesAC,hAAC,hOAC,hOI,hIC,?_⟩
  intro z hz
  have hApos : 0<A z := lt_of_lt_of_le (by norm_num) (hLower z hz)
  have hOBound : |O z|≤2 := by
    rw [hOEq z hz,abs_neg,abs_inv,abs_of_pos hApos,←one_div]
    apply (div_le_iff₀ hApos).2
    linarith only [hLower z hz]
  refine ⟨hOEq z hz,hOBound,hMoment z hz,hSumEq z hz,?_⟩
  change I z=(Scales.eta q L n)^2*((∑ i,CorrectedEnergyStatic.variance (μ n i (time tin τ z)))/(Scales.a q L n)^2)
  rw [hSumEq z hz]
  change (d⁻¹)^2*(∑ i,CorrectedEnergyStatic.variance (μ n i (time tin τ z)))=
    (Scales.eta q L n)^2*((∑ i,CorrectedEnergyStatic.variance (μ n i (time tin τ z)))/(d*Scales.eta q L n)^2)
  field_simp [hd.ne',(Scales.eta_pos q L n).ne']


/-- Every compact continuous nonnegative weight is admissible; the RHS remains uncapped. -/
theorem weighted_prefix {T q L δ S : ℝ} (hT : 0 < T) (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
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
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) :
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
    let y := fun z j => centers ν j z
    let A := fun z => Intrinsic.A (CenteredChart.axesCLM (y z)).1.1 (CenteredChart.axesCLM (y z)).1.2
    let O := fun z => τ*SourceActionRotationC0.rotation τ d (μ n) (time tin τ z)
    let I := fun z => ∑ i, CorrectedEnergyStatic.variance (ν i z)
    (∀ z∈Icc (0 : ℝ) S, (1/2 : ℝ)≤A z) →
    AbsolutelyContinuousOnInterval A 0 S ∧ AbsolutelyContinuousOnInterval O 0 S ∧
    Integrable (fun z=>|deriv O z|) ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
    ContinuousOn I (Icc (0 : ℝ) S) ∧
    ∀ (Z : ℝ→Plane) (r : ℝ), 0<r → r≤1/16 → 4*(d*r)<δ*Scales.R L n →
    (∀ z∈Ioo (0 : ℝ) S, ∀ k≤N, ∀ i, ∀ᵐ x∂(volume : Measure Plane),
      x∉Metric.closedBall (Z z+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k i (time tin τ z) x=0) →
    (∀ z∈Ioo (0 : ℝ) S, ∀ i, centers (μ n) i (time tin τ z)∈
      Metric.closedBall (Z z+(Scales.R L n : Plane)) (δ*Scales.R L n)) →
    (∀ z∈Ioo (0 : ℝ) S, ∀ i, ∀ᵐ x∂(volume : Measure Plane), x∉Metric.ball (centers ν i z) r → ν i z x=0) →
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
      (∫ z in 0..σ, w z*|deriv O z|) ≤
        384*(∫ z in 0..σ, w z*‖(CenteredChart.axesCLM (y z)).2‖^2)+
        (2304*τ*Scales.h L^Scales.beta q)*(∫ z in 0..σ, w z)+
        (24*(8192+256*(Scales.positionRatio q L n)^3))*(∫ z in 0..σ, w z*I z) := by
  dsimp only
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let y := fun z j => centers ν j z
  let A := fun z => Intrinsic.A (CenteredChart.axesCLM (y z)).1.1 (CenteredChart.axesCLM (y z)).1.2
  let O := fun z => τ*SourceActionRotationC0.rotation τ d (μ n) (time tin τ z)
  let I := fun z => ∑ i, CorrectedEnergyStatic.variance (ν i z)
  intro hLower
  obtain ⟨hyAC,hAxesAC,hAAC,hOAC,hOI,hIC,hClosed⟩ :=
    prefix_regularity hT hq hL hScale hδ hδmax hnN hS htin hEnd hflow hΩtr hΩ1 hΩTop
      μ μ₀ htr hInit h1 hTop hpos hmass hc hμ hLower
  refine ⟨hAAC,hOAC,hOI,hIC,?_⟩
  intro Z r hr hrmax hMargin hCarrier hCenters hCore hSep hz hw hξ hm hp σ hσ w hwC hwNon
  have hSub : Icc (0 : ℝ) σ⊆Icc (0 : ℝ) S := Icc_subset_Icc le_rfl hσ.2
  have hOU : AbsolutelyContinuousOnInterval O 0 σ := hOAC.mono (by
    rw [uIcc_of_le hσ.1,uIcc_of_le hS]
    exact hSub)
  have hDOI : IntervalIntegrable (fun z=>|deriv O z|) volume 0 σ := by
    simpa only [Real.norm_eq_abs] using hOU.intervalIntegrable_deriv.norm
  have hWI : IntervalIntegrable w volume 0 σ := hwC.intervalIntegrable_of_Icc hσ.1
  have hWDOI : IntervalIntegrable (fun z=>w z*|deriv O z|) volume 0 σ :=
    hDOI.continuousOn_mul (by simpa only [uIcc_of_le hσ.1] using hwC)
  have hXiC : ContinuousOn (fun z=>‖(CenteredChart.axesCLM (y z)).2‖^2) (Icc (0 : ℝ) S) :=
    ((hAxesAC.continuousOn.mono Icc_subset_uIcc).snd.norm).pow 2
  have hWXI : IntervalIntegrable (fun z=>w z*‖(CenteredChart.axesCLM (y z)).2‖^2) volume 0 σ :=
    (hwC.mul (hXiC.mono hSub)).intervalIntegrable_of_Icc hσ.1
  have hWII : IntervalIntegrable (fun z=>w z*I z) volume 0 σ :=
    (hwC.mul (hIC.mono hSub)).intervalIntegrable_of_Icc hσ.1
  let K := 2304*τ*Scales.h L^Scales.beta q
  let C := 24*(8192+256*(Scales.positionRatio q L n)^3)
  let RHS := fun z=>384*(w z*‖(CenteredChart.axesCLM (y z)).2‖^2)+K*w z+C*(w z*I z)
  have hRHSI : IntervalIntegrable RHS volume 0 σ :=
    ((hWXI.const_mul 384).add (hWI.const_mul K)).add (hWII.const_mul C)
  have hPointAll := HierarchySourceUncappedRotationRateC1.rotation_rate
    hT hq hL hScale hδ hδmax hnN hS htin hEnd hflow hΩtr hΩ1 hΩTop μ μ₀
    htr hInit h1 hTop hpos hmass hc hμ
  have hBound : ∀ᵐ z∂((volume : Measure ℝ).restrict (Icc 0 σ)), w z*|deriv O z|≤RHS z := by
    have hB : ∀ᵐ z∂((volume : Measure ℝ).restrict (Ioo 0 σ)), w z*|deriv O z|≤RHS z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hzσ
      have hzS : z∈Ioo (0 : ℝ) S := ⟨hzσ.1,hzσ.2.trans_le hσ.2⟩
      have hP := hPointAll z hzS (Z z) (hCarrier z hzS) (hCenters z hzS) r hr hrmax hMargin
        (hCore z hzS) (hSep z hzS) (hz z hzS) (hw z hzS) (hξ z hzS) (hm z hzS) (hp z hzS)
        (hLower z (Ioo_subset_Icc_self hzS))
      have hWz : 0≤w z := hwNon z (Ioo_subset_Icc_self hzσ)
      calc
        _≤w z*(384*‖(CenteredChart.axesCLM (y z)).2‖^2+K+C*I z) :=
          mul_le_mul_of_nonneg_left hP.2.2.2.2 hWz
        _=RHS z := by dsimp only [RHS];ring
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hB
  refine ⟨hOU,(intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1).mp hWDOI,
    (intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1).mp hWXI,
    (intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1).mp hWII,?_⟩
  calc
    _≤∫ z in 0..σ,RHS z := intervalIntegral.integral_mono_ae_restrict hσ.1 hWDOI hRHSI hBound
    _=_ := by
      dsimp only [RHS]
      rw [intervalIntegral.integral_add ((hWXI.const_mul 384).add (hWI.const_mul K)) (hWII.const_mul C),
        intervalIntegral.integral_add (hWXI.const_mul 384) (hWI.const_mul K)]
      simp only [intervalIntegral.integral_const_mul]
      rfl

end EulerLean.Patch.HierarchySourceUncappedRotationPrefixC1
