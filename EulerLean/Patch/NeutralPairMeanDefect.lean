import EulerLean.Patch.NeutralPairCentroidDynamics
import EulerLean.Patch.SourceMeanCenter

/-!
# The actual neutral-pair arithmetic-mean defect

Source: the neutral-pair application of the mean frame on PDF pp.24,80--81.
The common mutual point velocity cancels from the mean-frame defect, but
the shared double-integral ERROR remains. It must be estimated rather
than dropped. The actual same-flow centroid jets give the mean derivative
on one conull time set. The pointwise bounds below concern actual kernel
integrals and actual exterior Taylor errors, not prescribed error bounds.
No integrated rotation budget or full concentration theorem is assumed.
-/

noncomputable section
namespace EulerLean.Patch.NeutralPairMeanDefect

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open NeutralPairCentroidDynamics
open scoped ENNReal Topology

def meanRate (μ : Fin 2 → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane) (t : ℝ) : Plane :=
  (1 / 2 : ℝ) • (pairRate μ V 0 t + pairRate μ V 1 t)

theorem pointVelocity_eq (μ : Fin 2 → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane)
    (t : ℝ) (i : Fin 2) :
    PrescribedExteriorTransport.sourcePointVelocity strengths (centers μ) V t i =
      -kernel (separation μ t) + V t (centroid (μ i) t) := by
  have hk (a b : Plane) : kernel (a - b) = -kernel (b - a) := by
    rw [show a - b = -(b - a) by abel, kernel_neg]
  unfold PrescribedExteriorTransport.sourcePointVelocity
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  simp only [sub_self, kernel_zero, smul_zero, sub_zero]
  fin_cases i
  · norm_num [Fin.sum_univ_two, strengths, centers, centroid, separation, CorrectedEnergyStatic.center]
  · norm_num [Fin.sum_univ_two, strengths, centers, centroid, separation, CorrectedEnergyStatic.center]
    rw [hk]

/-- The actual shared error is retained in BOTH mean-frame equations. -/
theorem relative_eq (μ : Fin 2 → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane)
    (t : ℝ) (i : Fin 2) :
    PrescribedExteriorTransport.sourcePointVelocity strengths (centers μ) V t i - meanRate μ V t =
      (strengths i / 2) • (V t (centroid (μ 0) t) - V t (centroid (μ 1) t)) -
        sharedError μ t - (1 / 2 : ℝ) •
          (CentroidDynamics.exteriorError (μ 0) V t + CentroidDynamics.exteriorError (μ 1) V t) := by
  rw [pointVelocity_eq]
  fin_cases i <;> apply Complex.ext <;>
    simp [meanRate, pairRate, strengths] <;> ring

theorem norm_relative_le (μ : Fin 2 → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane)
    (t : ℝ) (i : Fin 2) :
    ‖PrescribedExteriorTransport.sourcePointVelocity strengths (centers μ) V t i - meanRate μ V t‖ ≤
      (1 / 2 : ℝ) * ‖V t (centroid (μ 0) t) - V t (centroid (μ 1) t)‖ + ‖sharedError μ t‖ +
        (1 / 2 : ℝ) * (‖CentroidDynamics.exteriorError (μ 0) V t‖ +
          ‖CentroidDynamics.exteriorError (μ 1) V t‖) := by
  rw [relative_eq]
  have hcoef : |strengths i / 2| = (1 / 2 : ℝ) := by fin_cases i <;> norm_num [strengths]
  calc
    _ ≤ ‖(strengths i / 2) • (V t (centroid (μ 0) t) - V t (centroid (μ 1) t))‖ +
        ‖sharedError μ t‖ + ‖(1 / 2 : ℝ) •
          (CentroidDynamics.exteriorError (μ 0) V t + CentroidDynamics.exteriorError (μ 1) V t)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (le_refl _))
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs, hcoef, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (show (0 : ℝ) ≤ 1 / 2 by norm_num))

/-- True cubic shared-error and centered Taylor estimates give the
actual mean-frame defect bound, retaining the shared error. -/
theorem norm_relative_le_variance_at {μ : Fin 2 → ℝ → Plane → ℝ}
    {V : ℝ → Plane → Plane} {t r ell A H : ℝ}
    (hr : 0 < r) (hell : 0 < ell) (hsep : ell ≤ ‖separation μ t‖)
    (hrd : r ≤ ‖separation μ t‖ / 8)
    (h1 : ∀ i, MemLp (μ i t) 1 volume) (hTop : ∀ i, MemLp (μ i t) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i t x)
    (hmass : ∀ i, (∫ x : Plane, μ i t x) = 1)
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centroid (μ i) t) r → μ i t x = 0)
    (hV : ∀ i x, ‖x - centroid (μ i) t‖ < 2 * r → ContDiffAt ℝ 2 (V t) x)
    (hH : ∀ i x, ‖x - centroid (μ i) t‖ < 2 * r → ‖fderiv ℝ (fderiv ℝ (V t)) x‖ ≤ H)
    (hcross : ‖V t (centroid (μ 0) t) - V t (centroid (μ 1) t)‖ ≤ A * ‖separation μ t‖)
    (i : Fin 2) :
    ‖PrescribedExteriorTransport.sourcePointVelocity strengths (centers μ) V t i - meanRate μ V t‖ ≤
      (A / 2) * ‖separation μ t‖ + (128 / ell ^ 3 + H / 2) *
        (CorrectedEnergyStatic.variance (μ 0 t) + CorrectedEnergyStatic.variance (μ 1 t)) := by
  have hd := hell.trans_le hsep
  have he := error_bounds_at h1 hTop hpos hmass hr (norm_pos_iff.mp hd) hrd hs hV hH
  have hJ : 0 ≤ CorrectedEnergyStatic.variance (μ 0 t) + CorrectedEnergyStatic.variance (μ 1 t) :=
    add_nonneg
      (integral_nonneg_of_ae ((hpos 0).mono fun _ hx => mul_nonneg hx (sq_nonneg _)))
      (integral_nonneg_of_ae ((hpos 1).mono fun _ hx => mul_nonneg hx (sq_nonneg _)))
  have hc : 128 / ‖separation μ t‖ ^ 3 ≤ 128 / ell ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hell 3) (pow_le_pow_left₀ hell.le hsep 3)
  have hshared := he.1.trans (mul_le_mul_of_nonneg_right hc hJ)
  calc
    _ ≤ (1 / 2 : ℝ) * ‖V t (centroid (μ 0) t) - V t (centroid (μ 1) t)‖ + ‖sharedError μ t‖ +
        (1 / 2 : ℝ) * (‖CentroidDynamics.exteriorError (μ 0) V t‖ +
          ‖CentroidDynamics.exteriorError (μ 1) V t‖) := norm_relative_le μ V t i
    _ ≤ (1 / 2 : ℝ) * (A * ‖separation μ t‖) +
        (128 / ell ^ 3) * (CorrectedEnergyStatic.variance (μ 0 t) + CorrectedEnergyStatic.variance (μ 1 t)) +
        (1 / 2 : ℝ) * (H * CorrectedEnergyStatic.variance (μ 0 t) +
          H * CorrectedEnergyStatic.variance (μ 1 t)) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hcross (by norm_num)) hshared)
        (mul_le_mul_of_nonneg_left (add_le_add (he.2 0).2 (he.2 1).2) (by norm_num))
    _ = _ := by ring

theorem sourceDefect_le_at {μ : Fin 2 → ℝ → Plane → ℝ} {V : ℝ → Plane → Plane}
    {t C : ℝ} (hC : 0 ≤ C) (hmean : deriv (SourceMeanCenter.center μ) t = meanRate μ V t)
    (hbound : ∀ i, ‖PrescribedExteriorTransport.sourcePointVelocity strengths (centers μ) V t i -
      meanRate μ V t‖ ≤ C) :
    (PrescribedExteriorTransport.sourceDefect strengths μ V (SourceMeanCenter.center μ)
      (deriv (SourceMeanCenter.center μ)) (fun _ => 0) t : ℝ) ≤ C := by
  have hh : PrescribedExteriorTransport.sourceDefect strengths μ V (SourceMeanCenter.center μ)
      (deriv (SourceMeanCenter.center μ)) (fun _ => 0) t ≤ (⟨C, hC⟩ : NNReal) := by
    apply Finset.sup_le
    intro i _
    change ‖PrescribedExteriorTransport.sourceRelativeVelocity strengths μ V
      (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) (fun _ => 0) t i‖₊ ≤ _
    apply NNReal.coe_le_coe.mp
    change ‖PrescribedExteriorTransport.sourceRelativeVelocity strengths μ V
      (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) (fun _ => 0) t i‖ ≤ C
    simpa only [PrescribedExteriorTransport.sourceRelativeVelocity, hmean, zero_smul, sub_zero,
      coe_nnnorm] using hbound i
  exact NNReal.coe_le_coe.mpr hh

/-- Actual same-flow transport supplies BOTH centroid jets before the
mean jet, and its literal derivative, are identified. -/
theorem transported_mean_derivative {T : ℝ} (hT : 0 < T)
    {μ : Fin 2 → ℝ → Plane → ℝ} {μ₀ : Fin 2 → Plane → ℝ} {u X Y V : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (fun y => μ 0 t y - μ 1 t y) x + V t x) :
    AbsolutelyContinuousOnInterval (SourceMeanCenter.center μ) 0 T ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (SourceMeanCenter.center μ) (meanRate μ V t) t ∧
          deriv (SourceMeanCenter.center μ) t = meanRate μ V t) := by
  have hd := transported_dynamics hT hflow htransport h1 hTop hpos hmass hc hμ hu hU hspeed hfield
  refine ⟨SourceMeanCenter.absolutelyContinuous_center (fun i => (hd.2.1 i).2), ?_⟩
  filter_upwards [hd.2.2.2.2] with t ht
  have hm := SourceMeanCenter.hasDerivAt_mean (b := centers μ) (fun i => ht.1 i)
  have hMean : HasDerivAt (SourceMeanCenter.center μ) (meanRate μ V t) t := by
    simpa only [SourceMeanCenter.center, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two,
      meanRate, one_div] using hm
  exact ⟨hMean, hMean.deriv⟩

end EulerLean.Patch.NeutralPairMeanDefect
