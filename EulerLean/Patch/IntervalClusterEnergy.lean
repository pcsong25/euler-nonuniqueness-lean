import EulerLean.Patch.IntervalExteriorEnergy
import EulerLean.Patch.IntervalPointEnergyTransport
import EulerLean.Patch.IntervalCentroidTransport
import EulerLean.Patch.RigidClusterEnergyTransport

/-!
# Actual cluster energy laws on an original positive finite interval

The SAME physical RLF transports every component on [0,T]. Genuine local
scalar extension, original continuum/point/centroid/variance FTCs, and
actual internal impulse cancellation prove the source Q and rigid Qbar
laws. The energy and rate functions are the existing literal definitions.
No normalized unit-canonical identity, centroid ODE, variance law or
corrected-energy equation is an input. No product-space Pt integrability
is asserted from the per-time support statement.
-/

noncomputable section
namespace EulerLean.Patch.IntervalClusterEnergy

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open scoped ENNReal Topology

/-- Actual temporal integrability, AC, derivative and every-time FTC. -/
def EnergyLaw (T : ℝ) (f g : ℝ → ℝ) : Prop :=
  Integrable g ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
    AbsolutelyContinuousOnInterval f 0 T ∧
    (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt f (g t) t) ∧
    ∀ t ∈ Icc (0 : ℝ) T, f t = f 0 + ∫ s in 0..t, g s

theorem energyLaw_of_ac_derivative {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 T)
    (hg : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt f (g t) t) :
    EnergyLaw T f g := by
  have he : deriv f =ᵐ[(volume : Measure ℝ).restrict (Icc 0 T)] g := by
    have hh := hg.mono fun _ ht => ht.deriv
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  have hi := ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hf.intervalIntegrable_deriv).congr he
  refine ⟨hi, hf, hg, fun t ht => ?_⟩
  have hsub : uIcc 0 t ⊆ uIcc (0 : ℝ) T := by
    simpa only [uIcc_of_le ht.1, uIcc_of_le hT] using Icc_subset_Icc le_rfl ht.2
  have hFTC : (∫ s in 0..t, g s) = f t - f 0 := by
    calc
      _ = ∫ s in 0..t, deriv f s := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact integral_congr_ae (he.filter_mono (ae_mono (Measure.restrict_mono
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl))).symm
      _ = _ := (hf.mono hsub).integral_deriv_eq_sub
  linarith

theorem ac_finset_sum {α : Type*} {T : ℝ} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) 0 T) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, f i t) 0 T := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simpa only [Finset.sum_empty] using
        (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ))).contDiffOn.absolutelyContinuousOnInterval
  | @insert i s hi ih =>
      intro hf
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem transported_patch_properties {T : ℝ} (hT : 0 < T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ x) (hmass : (∫ x : Plane, μ₀ x) = 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    MemLp (μ t) 1 volume ∧ MemLp (μ t) ⊤ volume ∧
      (∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ t x) ∧ (∫ x : Plane, μ t x) = 1 := by
  have ht' : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  have hh := CentroidDynamics.transported_patch_properties (hflow.normalize hT) (htransport.normalize hT)
    h1 hTop hpos hmass ht'
  have hμ : Flow.normalizedDensity T μ (t / T) = μ t := by
    funext x
    change μ (T * (t / T)) x = μ t x
    rw [show T * (t / T) = t by field_simp]
  rwa [hμ] at hh

theorem exists_common_support {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 < T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X) (hc : ∀ i, HasCompactSupport (μ₀ i))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U) :
    ∃ R > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ i t x = 0 := by
  have hspeedn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
      ‖Flow.normalizedVelocity T u t x‖ ≤ T * U := by
    calc
      _ = T * ‖u (T * t) x‖ := by simp only [Flow.normalizedVelocity, norm_smul, Real.norm_of_nonneg hT.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hspeed _ (Flow.normalizedTime hT ⟨t, ht⟩).property x) hT.le
  obtain ⟨R, hR, hs⟩ := ClusterVarianceDynamics.exists_common_support (hflow.normalize hT)
    (fun i => (htransport i).normalize hT) hc (mul_nonneg hT.le hU) hspeedn
  refine ⟨R, hR, fun t ht i => ?_⟩
  have ht' : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  have hh := hs (t / T) ht' i
  have hμ : Flow.normalizedDensity T (μ i) (t / T) = μ i t := by
    funext x
    change μ i (T * (t / T)) x = μ i t x
    rw [show T * (t / T) = t by field_simp]
  rwa [hμ] at hh

theorem total_transport {ι : Type*} [Fintype ι] {T : ℝ} (ε : ι → ℝ)
    {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ} {X : ℝ → Plane → Plane}
    (ht : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X) :
    Flow.ExactTransportOn T (total ε μ) (ClusterEnergy.vorticity ε μ₀) X := by
  intro t htphys
  filter_upwards [ae_all_iff.mpr (fun i => ht i t htphys)] with x hx
  exact Finset.sum_congr rfl fun i _ => congrArg (fun z : ℝ => ε i * z) (hx i)

theorem support_tube_total {ι : Type*} [Fintype ι] {T : ℝ} (ε : ι → ℝ)
    {μ : ι → ℝ → Plane → ℝ} {K : Set (ℝ × Plane)}
    (hTube : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane), μ i t x ≠ 0 → (t, x) ∈ K) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane), total ε μ t x ≠ 0 → (t, x) ∈ K := by
  intro t ht
  filter_upwards [ae_all_iff.mpr (fun i => hTube i t ht)] with x hx
  intro hn
  by_contra hout
  apply hn
  apply Finset.sum_eq_zero
  intro i _
  have hz : μ i t x = 0 := by_contra fun h => hout (hx i h)
  change ε i * μ i t x = 0
  rw [hz, mul_zero]

theorem local_weighted_integrable {w : Plane → ℝ} (hTop : MemLp w ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → w x = 0)
    {P : ℝ × Plane → ℝ} {K S : Set (ℝ × Plane)}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hP : ContDiffOn ℝ 1 P S)
    {t : ℝ} (hTube : ∀ᵐ x ∂(volume : Measure Plane), w x ≠ 0 → (t, x) ∈ K) :
    Integrable (fun x : Plane => w x * P (t, x)) volume ∧
      Integrable (fun x : Plane => w x * SpaceTimeScalarTransport.timeDerivative P (t, x)) volume := by
  obtain ⟨Pe, _, hPe, _, _, _, hKN, _, heq, hjet⟩ :=
    CompactScalarExtension.exists_spacetime_extension hK hS hKS hP
  have hiP : Integrable (fun x : Plane => w x * Pe (t, x)) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs
      (hPe.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hiPt := IntervalExteriorEnergy.partialTimeDensity_integrable hPe hTop hs t
  constructor
  · apply hiP.congr
    filter_upwards [hTube] with x hx
    by_cases hz : w x = 0
    · simp only [hz, zero_mul]
    · rw [heq (hKN (hx hz))]
  · apply hiPt.congr
    filter_upwards [hTube] with x hx
    by_cases hz : w x = 0
    · simp only [hz, zero_mul]
    · simp only [SpaceTimeScalarTransport.timeDerivative, hjet (hKN (hx hz))]

/-- Actual original-time raw Q, source (7.3), and positive rigid (7.4)
laws for the SAME local scalar and physical transported family. -/
theorem energy_transport_local {ι : Type*} [Fintype ι] [LinearOrder ι] {T : ℝ} (hT : 0 < T)
    (η : ℝ) (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hεsum : ∑ i, ε i = 0)
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
    {P : ℝ × Plane → ℝ} {K S : Set (ℝ × Plane)}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hP : ContDiffOn ℝ 1 P S)
    (hTube : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane), μ i t x ≠ 0 → (t, x) ∈ K)
    (hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, (t, centers μ i t) ∈ K)
    (hstream : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane), total ε μ t x ≠ 0 →
      perp (gradient (fun y : Plane => P (t, y)) x) = LogEnergyCancellation.exteriorField (total ε μ) u t x)
    (hstreamCenter : ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
      perp (gradient (fun y : Plane => P (t, y)) (centers μ i t)) =
        ClusterVarianceDynamics.exteriorField ε μ u t (centers μ i t))
    {ell : ℝ} (hell : 0 < ell)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ell ≤ ‖centers μ i t - centers μ j t‖)
    (c a : ℝ → Plane) {Ω : ℝ → ℝ} (hΩ : AbsolutelyContinuousOnInterval Ω 0 T) :
    EnergyLaw T (ClusterCorrectedTransport.energy η ε μ P) (rawRate ε μ P) ∧
      EnergyLaw T (ClusterCorrectedTransport.energy η ε μ P) (ClusterSourceEnergyRate.sourceRate ε μ u P) ∧
      EnergyLaw T (RigidClusterEnergyTransport.energy η ε μ P Ω)
        (RigidClusterEnergyTransport.sourceRate ε μ u P c a Ω) := by
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :=
    transported_patch_properties hT hflow (htransport i) (h1 i) (hTop i) (hpos i) (hmass i) ht
  obtain ⟨R, _, hs⟩ := exists_common_support hT hflow htransport hc hU hspeed
  have hi (i : ι) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :=
    local_weighted_integrable (hp t ht i).2.1 (hs t ht i) hK hS hKS hP (hTube i t ht)
  have hcent (i : ι) := IntervalCentroidTransport.centroid_transport hT hflow (htransport i)
    (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) hu hU hspeed
  have htotalSM : AEStronglyMeasurable (Function.uncurry (total ε μ))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => (hμ i).const_mul (ε i)
  have hcont := IntervalExteriorEnergy.correctedEnergy_transport_local hT hK hS hKS hP hflow
    (total_transport ε htransport) (ClusterEnergy.memLp_vorticity ε μ₀ h1)
    (ClusterEnergy.memLp_vorticity ε μ₀ hTop) (hasCompactSupport_vorticity ε hc)
    (ClusterEnergy.neutral_of_unit_masses ε μ₀ h1 hmass hεsum) htotalSM hu hU hspeed
    (support_tube_total ε hTube) hstream
  have hpoint := IntervalPointEnergyTransport.pointEnergy_transport_local hT ε (b := centers μ)
    (fun i => (hcent i).2.1) hell hsep hK hS hKS hP hCenters
  have hRawI : Integrable (rawRate ε μ P) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    hcont.1.sub hpoint.2.1
  have henergy (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) := energy_eq_difference η ε μ P t (fun i => (hi i t ht).1)
  have hprim (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      (∫ s in 0..t, rawRate ε μ P s) =
        (∫ s in 0..t, ExteriorEnergyCancellation.partialTimeRate P (total ε μ) s) -
          ∫ s in 0..t, PointEnergyTransport.rate ε (centers μ) P s := by
    have hle : (volume : Measure ℝ).restrict (Icc 0 t) ≤ (volume : Measure ℝ).restrict (Icc 0 T) :=
      Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl
    exact intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hcont.1.mono_measure hle))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hpoint.2.1.mono_measure hle))
  have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have hcont0 := (hcont.2.2.2 0 ht0).2.2.2
  simp only [intervalIntegral.integral_same, add_zero] at hcont0
  have hRawFTC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ClusterCorrectedTransport.energy η ε μ P t = ClusterCorrectedTransport.energy η ε μ P 0 +
        ∫ s in 0..t, rawRate ε μ P s := by
    rw [henergy t ht, henergy 0 ht0, (hcont.2.2.2 t ht).2.2.2, hpoint.2.2.2 t ht, hprim t ht, hcont0]
    ring
  obtain ⟨hRawAC, hRawHD⟩ := IntervalScalarTransport.regularity_of_integral_equation hT.le hRawI hRawFTC
  have hRawLaw : EnergyLaw T (ClusterCorrectedTransport.energy η ε μ P) (rawRate ε μ P) :=
    ⟨hRawI, hRawAC, hRawHD, hRawFTC⟩
  have hcentHD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),
      ∀ i, HasDerivAt (centers μ i) (centroidRate (μ i) u t) t := by
    have hh := ae_all_iff.mpr (fun i => (hcent i).2.2.1)
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  have hfield (t : ℝ) (x : Plane) : u t x =
      canonicalVelocity (ClusterEnergy.vorticity ε (fun i => μ i t)) x +
        ClusterVarianceDynamics.exteriorField ε μ u t x := by
    dsimp only [ClusterVarianceDynamics.exteriorField, ClusterVarianceDynamics.clusterVorticity]
    abel
  have hRawSource : rawRate ε μ P =ᵐ[(volume : Measure ℝ).restrict (Icc 0 T)]
      ClusterSourceEnergyRate.sourceRate ε μ u P := by
    filter_upwards [hu.prodMk_left, hcentHD, ae_restrict_mem measurableSet_Icc] with t hut hdt ht
    have hsrc (i : ι) := CentroidDynamics.sourceRate_eq_centroidRate ε μ u
      (ClusterVarianceDynamics.exteriorField ε μ u) (fun j => (hp t ht j).1)
      (fun j => (hp t ht j).2.1) (fun j => (hp t ht j).2.2.2) hut (hspeed t ht) (hfield t) i
    exact ClusterSourceEnergyRate.rawRate_eq_sourceRate_at ε μ u P t (fun i => (hi i t ht).2)
      (fun i => (hdt i).deriv.trans (hsrc i).2.2.2.symm) (hstreamCenter t ht)
  have hSrcI := hRawI.congr hRawSource
  have hSrcHD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt (ClusterCorrectedTransport.energy η ε μ P) (ClusterSourceEnergyRate.sourceRate ε μ u P t) t := by
    filter_upwards [hRawHD, hRawSource.filter_mono
      (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))] with t hdt het
    rwa [← het]
  have hSrcFTC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ClusterCorrectedTransport.energy η ε μ P t = ClusterCorrectedTransport.energy η ε μ P 0 +
        ∫ s in 0..t, ClusterSourceEnergyRate.sourceRate ε μ u P s := by
    rw [hRawFTC t ht]
    congr 1
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hRawSource.filter_mono (ae_mono (Measure.restrict_mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl)))
  have hSrcLaw : EnergyLaw T (ClusterCorrectedTransport.energy η ε μ P)
      (ClusterSourceEnergyRate.sourceRate ε μ u P) := ⟨hSrcI, hRawAC, hSrcHD, hSrcFTC⟩
  have hv (i : ι) := IntervalCentroidTransport.variance_transport hT hflow (htransport i)
    (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hmass i) (hμ i) hu hU hspeed
  have hvEq : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), ∀ i,
      ClusterVarianceDynamics.sourceRate ε μ u i t = MaterialMoment.varianceRate (μ i) u t := by
    filter_upwards [hu.prodMk_left, ae_restrict_mem measurableSet_Icc] with t hut ht
    exact fun i => (ClusterVarianceDynamics.split_at ε μ u i t (fun j => (hp t ht j).1)
      (fun j => (hp t ht j).2.1) (hp t ht i).2.2.2 (hs t ht) hut (hspeed t ht)).2.2.2
  have hSignedAC : AbsolutelyContinuousOnInterval (RigidClusterEnergyTransport.signedVariance ε μ) 0 T :=
    ac_finset_sum Finset.univ (fun i t => ε i * CorrectedEnergyStatic.variance (μ i t))
      (fun i _ => (hv i).2.1.const_mul (ε i))
  have hSignedHD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt (RigidClusterEnergyTransport.signedVariance ε μ)
        (RigidClusterEnergyTransport.signedVarianceRate ε μ u t) t := by
    filter_upwards [ae_all_iff.mpr (fun i => (hv i).2.2.1), hvEq.filter_mono
      (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))] with t hdt het
    exact HasDerivAt.fun_sum (fun i _ => by rw [het i]; exact (hdt i).const_mul (ε i))
  have hΩhalf : AbsolutelyContinuousOnInterval (fun t => Ω t / 2) 0 T := by
    simpa only [div_eq_mul_inv, mul_comm] using hΩ.const_mul (2 : ℝ)⁻¹
  have hRigidAC : AbsolutelyContinuousOnInterval (RigidClusterEnergyTransport.energy η ε μ P Ω) 0 T :=
    hRawAC.add (hΩhalf.fun_mul hSignedAC)
  have hproduct (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :=
    RigidClusterEnergyTransport.sourceRate_eq_productRate ε μ u P c a Ω t
      (fun i => (hp t ht i).1) (fun i => (hp t ht i).2.1) (hs t ht)
  have hΩHD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt Ω (deriv Ω t) t := by
    filter_upwards [hΩ.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with t ht htm
    exact (ht (by simpa only [uIcc_of_le hT.le] using Ioo_subset_Icc_self htm)).hasDerivAt
  have hRigidHD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt (RigidClusterEnergyTransport.energy η ε μ P Ω)
        (RigidClusterEnergyTransport.sourceRate ε μ u P c a Ω t) t := by
    filter_upwards [hSrcHD, hSignedHD, hΩHD, ae_restrict_mem measurableSet_Ioo] with t hQt hIt hΩt ht
    rw [hproduct t (Ioo_subset_Icc_self ht)]
    convert! hQt.add ((hΩt.div_const 2).mul hIt) using 1
    ring
  exact ⟨hRawLaw, hSrcLaw, energyLaw_of_ac_derivative hT.le hRigidAC hRigidHD⟩

end EulerLean.Patch.IntervalClusterEnergy
