import EulerLean.Patch.IntervalScalarTransport
import EulerLean.Patch.LocalParameterScalarTransport
import EulerLean.Foundation.TimeScalingFTC
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Actual local parameter material FTC on a positive physical interval

The parameter is only AC on [0,T]. The SAME scalar on parameter-space
times the physical plane is tested against the SAME transported density.
Normalization multiplies both the actual parameter derivative and the
entire velocity by T. Original rate integrability and its primitive are
recovered before original AC/AE conclusions are derived. No PDE or
canonical-field decomposition is altered by this generic calculus step.
-/

noncomputable section
namespace EulerLean.Patch.IntervalParameterTransport

open Set Filter MeasureTheory Euler TransportMoment ParameterScalarTransport
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Actual derivatives, including their fallback values, transform by
the true scalar chain formula. The full parameter and spatial direction
therefore receive the SAME factor before CLM linearity is used. -/
theorem rate_normalized (T : ℝ) (P : E × Plane → ℝ) (a : ℝ → E)
    (μ : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (t : ℝ) :
    rate P (fun s => a (T * s)) (Flow.normalizedDensity T μ) (Flow.normalizedVelocity T u) t =
      T * rate P a μ u (T * t) := by
  simp only [rate, differentialDensity, materialDirection, deriv_comp_mul_left,
    Flow.normalizedDensity, Flow.normalizedVelocity]
  have heq (x : Plane) : (T • deriv a (T * t), T • u (T * t) x) =
      T • (deriv a (T * t), u (T * t) x) := rfl
  simp_rw [heq, map_smul, smul_eq_mul]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

/-- Original local scalar material transport with actual finite-
dimensional AC parameters and one genuine compact parameter tube.
All temporal laws and every-time weighted values are conclusions. -/
theorem moment_transport_local {T : ℝ} (hT : 0 < T)
    {P : E × Plane → ℝ} {K S : Set (E × Plane)}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hP : ContDiffOn ℝ 1 P S)
    {a : ℝ → E} (ha : AbsolutelyContinuousOnInterval a 0 T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane),
      μ t x ≠ 0 → (a t, x) ∈ K) :
    Integrable (fun x : Plane => μ₀ x * P (a 0, x)) volume ∧
      Integrable (rate P a μ u) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AbsolutelyContinuousOnInterval (moment P a μ) 0 T ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (moment P a μ) (rate P a μ u t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x : Plane => μ t x * P (a t, x)) volume ∧
        moment P a μ t = (∫ x : Plane, μ₀ x * P (a 0, x)) + ∫ s in 0..t, rate P a μ u s := by
  let an : ℝ → E := fun t => a (T * t)
  let μn := Flow.normalizedDensity T μ
  let un := Flow.normalizedVelocity T u
  have hμn : AEStronglyMeasurable (Function.uncurry μn) WeakEquation.spacetimeVolume := by
    rw [spacetimeVolume_eq_timeMeasure_prod]
    exact TimeScalingMeasure.aestronglyMeasurable_normalize (volume : Measure Plane) hT hμ
  have hun : AEStronglyMeasurable (Function.uncurry un) WeakEquation.spacetimeVolume := by
    rw [spacetimeVolume_eq_timeMeasure_prod]
    exact (TimeScalingMeasure.aestronglyMeasurable_normalize (volume : Measure Plane) hT hu).const_smul T
  have hspeedn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) : ‖un t x‖ ≤ T * U := by
    calc
      _ = T * ‖u (T * t) x‖ := by simp only [un, Flow.normalizedVelocity, norm_smul, Real.norm_of_nonneg hT.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hspeed _ (Flow.normalizedTime hT ⟨t, ht⟩).property x) hT.le
  have hn := LocalParameterScalarTransport.moment_transport_local hK hS hKS hP (ACTimeScaling.normalize hT ha)
    (hflow.normalize hT) (htransport.normalize hT) hμ₀ hc hμn hun (mul_nonneg hT.le hU) hspeedn
    (fun t ht => hTube _ (Flow.normalizedTime hT ⟨t, ht⟩).property)
  have hscale : ∀ t, rate P an μn un t = T * rate P a μ u (T * t) := rate_normalized T P a μ u
  have hi := TimeScalingFTC.integrable_original hT hn.2.2.2.1 hscale
  have hFTC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      Integrable (fun x : Plane => μ t x * P (a t, x)) volume ∧
        moment P a μ t = (∫ x : Plane, μ₀ x * P (a 0, x)) + ∫ s in 0..t, rate P a μ u s := by
    have ht' : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
    have hh := hn.2.2.2.2.2.2 (t / T) ht'
    have he : T * (t / T) = t := by field_simp
    have hprim := TimeScalingFTC.integral_original hT hscale t
    rw [hprim] at hh
    simpa only [an, μn, Flow.normalizedDensity, moment, he, mul_zero] using hh
  obtain ⟨hac, hd⟩ := IntervalScalarTransport.regularity_of_integral_equation hT.le hi
    (fun t ht => (hFTC t ht).2)
  exact ⟨by simpa only [mul_zero] using hn.1, hi, hac, hd, hFTC⟩

end EulerLean.Patch.IntervalParameterTransport
