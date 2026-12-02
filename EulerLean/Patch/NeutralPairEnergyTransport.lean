import EulerLean.Patch.NeutralPairCentroidDynamics
import EulerLean.Patch.RigidEnergyRateEstimate
import EulerLean.Patch.ActualAdaptedTimeBounds

/-!
# Actual neutral-pair energy and cancellation

Source: Section 7.2, PDF pp.80--81. The literal pair energy has the
normalization (4 pi)^(-1), the external moment with a minus sign, and
the point energy log|b_plus-b_minus|-P(b_plus)+P(b_minus). Its source
rate has a NEGATIVE centered-material remainder sum. The same negative
mutual velocity cancels in the internal work, leaving only the exterior
velocity difference paired with the actual shared double-integral error.
All temporal laws below come from genuine same-flow transport. The
quantitative estimate retains the source's cross-center velocity bound;
local derivative bounds on disjoint balls cannot replace it.
No concentration, separation bootstrap or full Lemma 3.3 is asserted.
-/

noncomputable section
namespace EulerLean.Patch.NeutralPairEnergyTransport

open Set Filter MeasureTheory Euler TransportMoment NeutralPairCentroidDynamics
open ClusterCorrectedTransport
open scoped ENNReal Topology

def exterior (μ : Fin 2 → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) : ℝ → Plane → Plane :=
  ClusterVarianceDynamics.exteriorField strengths μ u

def pointVelocity (μ : Fin 2 → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (t : ℝ) (i : Fin 2) : Plane :=
  -kernel (separation μ t) + exterior μ u t (centroid (μ i) t)

/-- The literal signed pair energy from PDFp80, with no normalization in K. -/
def energy (η : ℝ) (μ : Fin 2 → ℝ → Plane → ℝ) (P : ℝ × Plane → ℝ) (t : ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ * (∫ x : Plane, ‖canonicalVelocity (fun y => μ 0 t y - μ 1 t y) x‖ ^ 2) -
    (∫ x : Plane, (μ 0 t x - μ 1 t x) * P (t, x)) -
    (Real.log ‖separation μ t‖ - P (t, centroid (μ 0) t) + P (t, centroid (μ 1) t)) -
    LogEnergyIntegrability.selfEnergy (DiskDensity.density η)

def rate (μ : Fin 2 → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (P : ℝ × Plane → ℝ) (t : ℝ) : ℝ :=
  -(∑ i, strengths i * CenteredStreamRate.centeredRate (μ i t) P
      (Function.uncurry (exterior μ u)) t (pointVelocity μ u t i)) -
    inner ℝ (perp (exterior μ u t (centroid (μ 0) t) -
      exterior μ u t (centroid (μ 1) t))) (sharedError μ t)

theorem pointHamiltonian_eq (μ : Fin 2 → Plane → ℝ) :
    CorrectedEnergyStatic.pointHamiltonian strengths μ =
      Real.log ‖CorrectedEnergyStatic.center (μ 0) - CorrectedEnergyStatic.center (μ 1)‖ := by
  norm_num [CorrectedEnergyStatic.pointHamiltonian, Finset.sum_filter, Fin.sum_univ_two,
    strengths, AdaptedRadius.G0]

/-- The single signed external moment is expanded only after both true
component weighted integrals are known integrable. -/
theorem energy_eq_cluster (η : ℝ) (μ : Fin 2 → ℝ → Plane → ℝ)
    (P : ℝ × Plane → ℝ) (t : ℝ)
    (hi : ∀ i, Integrable (fun x : Plane => μ i t x * P (t, x)) volume) :
    energy η μ P t = ClusterCorrectedTransport.energy η strengths μ P t := by
  have hm := moment_total_eq_sum strengths (fun i => μ i t) (fun x => P (t, x)) hi
  rw [vorticity_eq] at hm
  unfold energy ClusterCorrectedTransport.energy CorrectedEnergyStatic.correctedEnergy
  rw [pointHamiltonian_eq]
  unfold ClusterEnergy.kineticEnergy
  rw [vorticity_eq, hm]
  norm_num [Fin.sum_univ_two, strengths]
  simp only [separation, centroid, CorrectedEnergyStatic.center]
  ring

theorem pointVelocity_eq {μ : Fin 2 → ℝ → Plane → ℝ} {u : ℝ → Plane → Plane}
    {P : ℝ × Plane → ℝ} {t : ℝ}
    (hstream : ∀ i, perp (gradient (fun y : Plane => P (t, y)) (centers μ i t)) =
      exterior μ u t (centers μ i t)) (i : Fin 2) :
    PointEnergyVelocity.pointVelocity strengths (centers μ) P t i = pointVelocity μ u t i := by
  rw [ClusterSourceEnergyRate.pointVelocity_eq strengths μ u P t hstream i]
  unfold CentroidDynamics.pointVelocity
  rw [NeutralPairCentroidDynamics.pointField_eq]
  rfl

/-- The actual shared singular integral occurs twice with opposite signs;
the common -K(d) disappears without estimating its magnitude. -/
theorem internal_work_eq {μ : Fin 2 → ℝ → Plane → ℝ} {u : ℝ → Plane → Plane}
    {P : ℝ × Plane → ℝ} {t : ℝ}
    (h1 : ∀ i, MemLp (μ i t) 1 volume) (hTop : ∀ i, MemLp (μ i t) ⊤ volume)
    (hstream : ∀ i, perp (gradient (fun y : Plane => P (t, y)) (centers μ i t)) =
      exterior μ u t (centers μ i t)) :
    (∑ i, strengths i * inner ℝ
      (perp (PointEnergyVelocity.pointVelocity strengths (centers μ) P t i))
      (CentroidDynamics.internalError strengths μ i t)) =
      inner ℝ (perp (exterior μ u t (centroid (μ 0) t) -
        exterior μ u t (centroid (μ 1) t))) (sharedError μ t) := by
  simp_rw [pointVelocity_eq hstream, internalError_eq_shared h1 hTop]
  norm_num [Fin.sum_univ_two, strengths]
  simp only [pointVelocity, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]
  ring

theorem sourceRate_eq {μ : Fin 2 → ℝ → Plane → ℝ} {u : ℝ → Plane → Plane}
    {P : ℝ × Plane → ℝ} {t : ℝ}
    (h1 : ∀ i, MemLp (μ i t) 1 volume) (hTop : ∀ i, MemLp (μ i t) ⊤ volume)
    (hstream : ∀ i, perp (gradient (fun y : Plane => P (t, y)) (centers μ i t)) =
      exterior μ u t (centers μ i t)) :
    ClusterSourceEnergyRate.sourceRate strengths μ u P t = rate μ u P t := by
  unfold ClusterSourceEnergyRate.sourceRate rate
  rw [internal_work_eq h1 hTop hstream]
  simp_rw [pointVelocity_eq hstream]
  rfl

/-- Both material remainders are genuinely integrable before the exact
negative-sum formula from PDFp80 is asserted. -/
theorem rate_eq_remainders_at {μ : Fin 2 → ℝ → Plane → ℝ} {u : ℝ → Plane → Plane}
    {P : ℝ × Plane → ℝ} {t r : ℝ} (hr : 0 < r)
    (hTop : ∀ i, MemLp (μ i t) ⊤ volume) (hmass : ∀ i, (∫ x : Plane, μ i t x) = 1)
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centroid (μ i) t) r → μ i t x = 0)
    (hP : ∀ i x, ‖x - centroid (μ i) t‖ < 2 * r → ContDiffAt ℝ 2 P (t, x))
    (hstream : ∀ i x, ‖x - centroid (μ i) t‖ < 2 * r →
      perp (gradient (fun y : Plane => P (t, y)) x) = exterior μ u t x) :
    (∀ i, Integrable (fun x : Plane => μ i t x * CenteredStreamRate.remainder
      (AdaptedTimeDerivative.materialScalar P t (pointVelocity μ u t i)) (centroid (μ i) t) x) volume) ∧
      rate μ u P t =
        -(∑ i, strengths i * ∫ x : Plane, μ i t x * CenteredStreamRate.remainder
          (AdaptedTimeDerivative.materialScalar P t (pointVelocity μ u t i)) (centroid (μ i) t) x) -
        inner ℝ (perp (exterior μ u t (centroid (μ 0) t) -
          exterior μ u t (centroid (μ 1) t))) (sharedError μ t) := by
  have hh (i : Fin 2) := CenteredStreamRate.centeredRate_eq_remainder (μ := μ i t)
    (P := P) (V := Function.uncurry (exterior μ u)) (t := t) hr (hTop i) (hmass i)
    (hs i) (hP i) (hstream i) (pointVelocity μ u t i)
  refine ⟨fun i => (hh i).2.2.2.1, ?_⟩
  unfold rate
  simp_rw [(hh _).2.2.2.2.2]
  rfl

/-- Original-time AC, true rate integrability, a.e. derivative and every
time FTC for the literal pair Q. All slice norms, weighted stream
integrabilities and centroid dynamics are derived from the SAME RLF.
The local scalar needs only C1 on an actual compact support/center tube.
No energy or centroid equation is an input. -/
theorem energy_transport_local {T : ℝ} (hT : 0 < T)
    (η : ℝ) (μ : Fin 2 → ℝ → Plane → ℝ) (μ₀ : Fin 2 → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
    {P : ℝ × Plane → ℝ} {K S : Set (ℝ × Plane)}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hP : ContDiffOn ℝ 1 P S)
    (hTube : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane),
      μ i t x ≠ 0 → (t, x) ∈ K)
    (hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, (t, centers μ i t) ∈ K)
    (hstream : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane),
      μ 0 t x - μ 1 t x ≠ 0 →
      perp (gradient (fun y : Plane => P (t, y)) x) = exterior μ u t x)
    (hstreamCenter : ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
      perp (gradient (fun y : Plane => P (t, y)) (centers μ i t)) =
        exterior μ u t (centers μ i t))
    {ell : ℝ} (hell : 0 < ell)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ell ≤ ‖separation μ t‖) :
    IntervalClusterEnergy.EnergyLaw T (energy η μ P) (rate μ u P) := by
  have hsep' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i j : Fin 2) (hne : i ≠ j) :
      ell ≤ ‖centers μ i t - centers μ j t‖ := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact hsep t ht
    · change ell ≤ ‖centroid (μ 1) t - centroid (μ 0) t‖
      rw [norm_sub_rev]
      exact hsep t ht
    · exact (hne rfl).elim
  have hz : AbsolutelyContinuousOnInterval (fun _ : ℝ => (0 : ℝ)) 0 T :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ))).contDiffOn.absolutelyContinuousOnInterval
  have hs' : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane),
      total strengths μ t x ≠ 0 → perp (gradient (fun y : Plane => P (t, y)) x) =
        LogEnergyCancellation.exteriorField (total strengths μ) u t x := by
    intro t ht
    have hh := hstream t ht
    simpa only [total, vorticity_eq, exterior, ClusterVarianceDynamics.exteriorField,
      ClusterVarianceDynamics.clusterVorticity, LogEnergyCancellation.exteriorField] using hh
  have hmain := (IntervalClusterEnergy.energy_transport_local hT η strengths μ μ₀ hflow
    htransport h1 hTop hpos hmass hc (by norm_num [Fin.sum_univ_two, strengths]) hμ hu
    hU hspeed hK hS hKS hP hTube hCenters hs' hstreamCenter hell hsep'
    (fun _ => 0) (fun _ => 0) hz).2.1
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) :=
    IntervalClusterEnergy.transported_patch_properties hT hflow (htransport i)
      (h1 i) (hTop i) (hpos i) (hmass i) ht
  obtain ⟨R, _, hs⟩ := IntervalClusterEnergy.exists_common_support hT hflow htransport hc hU hspeed
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      energy η μ P t = ClusterCorrectedTransport.energy η strengths μ P t :=
    energy_eq_cluster η μ P t fun i => (IntervalClusterEnergy.local_weighted_integrable
      (hp t ht i).2.1 (hs t ht i) hK hS hKS hP (hTube i t ht)).1
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ClusterSourceEnergyRate.sourceRate strengths μ u P t = rate μ u P t :=
    sourceRate_eq (fun i => (hp t ht i).1) (fun i => (hp t ht i).2.1) (hstreamCenter t ht)
  have hi : Integrable (rate μ u P) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    hmain.1.congr ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hg t ht)
  have hFTC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      energy η μ P t = energy η μ P 0 + ∫ s in 0..t, rate μ u P s := by
    rw [he t ht, he 0 ⟨le_rfl, hT.le⟩, hmain.2.2.2 t ht]
    congr 1
    apply intervalIntegral.integral_congr_ae
    exact Eventually.of_forall fun s hs => hg s
      ⟨(min_eq_left ht.1 ▸ hs.1).le, (max_eq_right ht.1 ▸ hs.2).trans ht.2⟩
  obtain ⟨hac, hd⟩ := IntervalScalarTransport.regularity_of_integral_equation hT.le hi hFTC
  exact ⟨hi, hac, hd, hFTC⟩

/-- The actual pair rate is bounded using the genuine material Jacobian
on BOTH receiving balls for EACH frozen point direction. The explicit
cross-center estimate is essential. The shared singular error is proved
from the actual double kernel integral, rather than supplied as a bound. -/
theorem rate_bound_at {μ : Fin 2 → ℝ → Plane → ℝ} {u : ℝ → Plane → Plane}
    {P : ℝ × Plane → ℝ} {t r ell A B : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (ht : t ∈ I) (hr : 0 < r) (hell : 0 < ell)
    (hsep : ell ≤ ‖separation μ t‖) (hrd : r ≤ ‖separation μ t‖ / 8)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : ∀ i, MemLp (μ i t) 1 volume) (hTop : ∀ i, MemLp (μ i t) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i t x)
    (hmass : ∀ i, (∫ x : Plane, μ i t x) = 1)
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centroid (μ i) t) r → μ i t x = 0)
    (hV : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (exterior μ u))
      (I ×ˢ Metric.ball (centroid (μ i) t) (2 * r)))
    (hdiv : ∀ i, ∀ s ∈ I, ∀ x ∈ Metric.ball (centroid (μ i) t) (2 * r),
      LinearMap.trace ℝ Plane
        (MaterialStreamHessian.spatialJacobian (Function.uncurry (exterior μ u)) (s, x)).toLinearMap = 0)
    (hP : ∀ i, ∀ s ∈ I, ∀ x ∈ Metric.ball (centroid (μ i) t) (2 * r), ContDiffAt ℝ 3 P (s, x))
    (hstream : ∀ i, ∀ s ∈ I, ∀ x ∈ Metric.ball (centroid (μ i) t) (2 * r),
      perp (gradient (fun z => P (s, z)) x) = exterior μ u s x)
    (hmaterial : ∀ i j x, ‖x - centroid (μ j) t‖ < 2 * r →
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry (exterior μ u))
        (pointVelocity μ u t i) (t, x)‖ ≤ B)
    (hcross : ‖exterior μ u t (centroid (μ 0) t) - exterior μ u t (centroid (μ 1) t)‖ ≤
      A * ‖separation μ t‖) :
    (∀ i, Integrable (fun x : Plane => μ i t x * CenteredStreamRate.remainder
      (AdaptedTimeDerivative.materialScalar P t (pointVelocity μ u t i)) (centroid (μ i) t) x) volume) ∧
      |rate μ u P t| ≤ (1 + 128 / ell ^ 2) * (A + B) *
        (CorrectedEnergyStatic.variance (μ 0 t) + CorrectedEnergyStatic.variance (μ 1 t)) := by
  have hj (i : Fin 2) := CenteredStreamRate.local_scalar_rate_bound (μ := μ i t)
    (P := P) (V := Function.uncurry (exterior μ u)) hI hr (hTop i) (hpos i) (hmass i)
    (hs i) (hV i) (hdiv i) (hP i) (hstream i) ht (pointVelocity μ u t i)
    (hmaterial i i)
  have hJ (i : Fin 2) : 0 ≤ CorrectedEnergyStatic.variance (μ i t) :=
    integral_nonneg_of_ae ((hpos i).mono fun x hx => mul_nonneg hx (sq_nonneg _))
  let J := CorrectedEnergyStatic.variance (μ 0 t) + CorrectedEnergyStatic.variance (μ 1 t)
  have hJ0 : 0 ≤ J := add_nonneg (hJ 0) (hJ 1)
  have hd : 0 < ‖separation μ t‖ := hell.trans_le hsep
  have he := CentroidAveragingError.pairAverage_centroid_error (h1 0) (hTop 0) (h1 1) (hTop 1)
    (hpos 0) (hpos 1) (hmass 0) (hmass 1) hr hd hrd (hs 0) (hs 1)
    (le_refl ‖separation μ t‖)
  have hshared : ‖sharedError μ t‖ ≤ (128 / ‖separation μ t‖ ^ 3) * J := by
    rw [show sharedError μ t = -(CentroidAveragingError.pairAverage (μ 0 t) (μ 1 t) -
      kernel (separation μ t)) by unfold sharedError; abel, norm_neg]
    exact he
  have hc : |inner ℝ (perp (exterior μ u t (centroid (μ 0) t) -
      exterior μ u t (centroid (μ 1) t))) (sharedError μ t)| ≤ (128 * A / ell ^ 2) * J := by
    calc
      _ ≤ ‖exterior μ u t (centroid (μ 0) t) - exterior μ u t (centroid (μ 1) t)‖ *
          ‖sharedError μ t‖ := by
        have hh := norm_inner_le_norm (𝕜 := ℝ)
          (perp (exterior μ u t (centroid (μ 0) t) - exterior μ u t (centroid (μ 1) t))) (sharedError μ t)
        simpa only [Real.norm_eq_abs, norm_perp] using hh
      _ ≤ (A * ‖separation μ t‖) * ((128 / ‖separation μ t‖ ^ 3) * J) :=
        mul_le_mul hcross hshared (norm_nonneg _) (mul_nonneg hA hd.le)
      _ = (128 * A / ‖separation μ t‖ ^ 2) * J := by field_simp
      _ ≤ (128 * A / ell ^ 2) * J := by
        apply mul_le_mul_of_nonneg_right _ hJ0
        exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hell)
          (sq_le_sq₀ hell.le hd.le |>.mpr hsep)
  have hjSum : |∑ i, strengths i * CenteredStreamRate.centeredRate (μ i t) P
      (Function.uncurry (exterior μ u)) t (pointVelocity μ u t i)| ≤ B * J := by
    have hh := RigidEnergyRateEstimate.abs_signed_sum_le strengths
      (fun i => CenteredStreamRate.centeredRate (μ i t) P (Function.uncurry (exterior μ u)) t
        (pointVelocity μ u t i)) (fun i => CorrectedEnergyStatic.variance (μ i t))
      (by intro i; fin_cases i <;> norm_num [strengths]) (fun i => (hj i).2.2)
    simpa only [Fin.sum_univ_two, J] using hh
  refine ⟨fun i => (hj i).1, ?_⟩
  calc
    _ ≤ B * J + (128 * A / ell ^ 2) * J :=
      (abs_sub _ _).trans (add_le_add (by simpa only [abs_neg] using hjSum) hc)
    _ ≤ (1 + 128 / ell ^ 2) * (A + B) * J := by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ hJ0
      have hp : 0 ≤ 128 / ell ^ 2 := by positivity
      rw [show 128 * A / ell ^ 2 = (128 / ell ^ 2) * A by ring]
      nlinarith [mul_nonneg hp hB]

/-- The ABSOLUTE-value comparison on PDFp81. The scalar Hessian bound
is derived from the actual stream equality and actual spatial DV bound.
Both component stream moments and variances are integrable before Q is
identified with the cluster expression. No deficit sign is required. -/
theorem static_comparison (η : ℝ) {μ : Fin 2 → ℝ → Plane → ℝ}
    {u : ℝ → Plane → Plane} {P : ℝ × Plane → ℝ} {t r ell A : ℝ}
    (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 8)
    (hsep : ell ≤ ‖separation μ t‖)
    (h1 : ∀ i, MemLp (μ i t) 1 volume) (hTop : ∀ i, MemLp (μ i t) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i t x)
    (hmass : ∀ i, (∫ x : Plane, μ i t x) = 1)
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centroid (μ i) t) r → μ i t x = 0)
    (hP : ∀ i x, ‖x - centroid (μ i) t‖ < 2 * r →
      ContDiffAt ℝ 2 (fun y : Plane => P (t, y)) x)
    (hV : ∀ i x, ‖x - centroid (μ i) t‖ < 2 * r →
      DifferentiableAt ℝ (exterior μ u t) x)
    (hstream : ∀ i x, ‖x - centroid (μ i) t‖ < 2 * r →
      perp (gradient (fun y : Plane => P (t, y)) x) = exterior μ u t x)
    (hA : ∀ i x, ‖x - centroid (μ i) t‖ < 2 * r → ‖fderiv ℝ (exterior μ u t) x‖ ≤ A) :
    (∀ i, Integrable (fun x : Plane => μ i t x * P (t, x)) volume ∧
      Integrable (fun x : Plane => μ i t x * ‖x - centroid (μ i) t‖ ^ 2) volume) ∧
      |energy η μ P t + (1 / 2 : ℝ) *
        (CorrectedEnergyStatic.deficit η (μ 0 t) + CorrectedEnergyStatic.deficit η (μ 1 t))| ≤
        (32 / ell ^ 2 + A) *
          (CorrectedEnergyStatic.variance (μ 0 t) + CorrectedEnergyStatic.variance (μ 1 t)) := by
  have hsep' (i j : Fin 2) (hne : i ≠ j) :
      ell ≤ ‖CorrectedEnergyStatic.center (μ i t) - CorrectedEnergyStatic.center (μ j t)‖ := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact hsep
    · rw [norm_sub_rev]; exact hsep
    · exact (hne rfl).elim
  have hH (i : Fin 2) (x : Plane) (hx : ‖x - centroid (μ i) t‖ < 2 * r) :
      ‖AdaptedDerivativeBounds.secondDerivative (fun y : Plane => P (t, y)) x‖ ≤ A := by
    rw [ActualAdaptedTimeBounds.norm_secondDerivative_slice Metric.isOpen_ball
      (fun y hy => hstream i y (by simpa only [Metric.mem_ball, dist_eq_norm] using hy))
      (by simpa only [Metric.mem_ball, dist_eq_norm] using hx) (hV i x hx)]
    exact hA i x hx
  have hh := CorrectedEnergyStatic.correctedEnergy_bound η strengths (fun i => μ i t)
    (fun x => P (t, x)) (by intro i; fin_cases i <;> norm_num [strengths]) h1 hTop hpos hmass
    (by norm_num [Fin.sum_univ_two, strengths]) hr hell hrl hs hsep' hP hH
  refine ⟨hh.1, ?_⟩
  rw [energy_eq_cluster η μ P t (fun i => (hh.1 i).1)]
  simpa only [ClusterCorrectedTransport.energy, Fin.sum_univ_two, Fintype.card_fin,
    Nat.cast_ofNat, mul_one, mul_zero, mul_add, show (16 : ℝ) * 2 = 32 by norm_num] using hh.2

/-- The quantitative slice bound for actual transported patches; every
current L1/L-infinity, nonnegativity and unit-mass premise is discharged
from the original-time flow and initial data. Together with
`energy_transport_local` this bounds the actual a.e. Q derivative. -/
theorem transported_rate_bound_at {T : ℝ} (hT : 0 < T)
    {μ : Fin 2 → ℝ → Plane → ℝ} {μ₀ : Fin 2 → Plane → ℝ}
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1)
    {P : ℝ × Plane → ℝ} {t r ell A B : ℝ} (htphys : t ∈ Icc (0 : ℝ) T) {I : Set ℝ}
    (hI : IsOpen I) (ht : t ∈ I) (hr : 0 < r) (hell : 0 < ell)
    (hsep : ell ≤ ‖separation μ t‖) (hrd : r ≤ ‖separation μ t‖ / 8)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centroid (μ i) t) r → μ i t x = 0)
    (hV : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (exterior μ u))
      (I ×ˢ Metric.ball (centroid (μ i) t) (2 * r)))
    (hdiv : ∀ i, ∀ s ∈ I, ∀ x ∈ Metric.ball (centroid (μ i) t) (2 * r),
      LinearMap.trace ℝ Plane
        (MaterialStreamHessian.spatialJacobian (Function.uncurry (exterior μ u)) (s, x)).toLinearMap = 0)
    (hP : ∀ i, ∀ s ∈ I, ∀ x ∈ Metric.ball (centroid (μ i) t) (2 * r), ContDiffAt ℝ 3 P (s, x))
    (hstream : ∀ i, ∀ s ∈ I, ∀ x ∈ Metric.ball (centroid (μ i) t) (2 * r),
      perp (gradient (fun z => P (s, z)) x) = exterior μ u s x)
    (hmaterial : ∀ i j x, ‖x - centroid (μ j) t‖ < 2 * r →
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry (exterior μ u))
        (pointVelocity μ u t i) (t, x)‖ ≤ B)
    (hcross : ‖exterior μ u t (centroid (μ 0) t) - exterior μ u t (centroid (μ 1) t)‖ ≤
      A * ‖separation μ t‖) :
    (∀ i, Integrable (fun x : Plane => μ i t x * CenteredStreamRate.remainder
      (AdaptedTimeDerivative.materialScalar P t (pointVelocity μ u t i)) (centroid (μ i) t) x) volume) ∧
      |rate μ u P t| ≤ (1 + 128 / ell ^ 2) * (A + B) *
        (CorrectedEnergyStatic.variance (μ 0 t) + CorrectedEnergyStatic.variance (μ 1 t)) := by
  have hp (i : Fin 2) := IntervalClusterEnergy.transported_patch_properties hT hflow (htransport i)
    (h1 i) (hTop i) (hpos i) (hmass i) htphys
  exact rate_bound_at hI ht hr hell hsep hrd hA hB (fun i => (hp i).1)
    (fun i => (hp i).2.1) (fun i => (hp i).2.2.1) (fun i => (hp i).2.2.2)
    hs hV hdiv hP hstream hmaterial hcross

end EulerLean.Patch.NeutralPairEnergyTransport
