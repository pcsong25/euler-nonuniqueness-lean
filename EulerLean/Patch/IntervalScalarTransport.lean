import EulerLean.Euler.IntervalFlow
import EulerLean.Foundation.TimeScalingMeasure
import EulerLean.Patch.SpaceTimeScalarTransport

/-!
# Genuine scalar material transport on an arbitrary positive interval

The time change uses the actual velocity factor T. Scalar differentiation
and the time integral retain this factor before changing variables back.
No unit-circulation or Euler scaling identity is assumed.
-/

noncomputable section
namespace EulerLean.Patch.IntervalScalarTransport

open Set Filter MeasureTheory Euler TransportMoment
open scoped Topology

def normalizedScalar (T : ℝ) (P : ℝ × Plane → ℝ) (p : ℝ × Plane) : ℝ := P (T * p.1, p.2)

theorem contDiff_normalizedScalar {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P) (T : ℝ) :
    ContDiff ℝ 1 (normalizedScalar T P) :=
  hP.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)

theorem fderiv_normalizedScalar_apply {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    (T : ℝ) (p v : ℝ × Plane) :
    fderiv ℝ (normalizedScalar T P) p v = fderiv ℝ P (T * p.1, p.2) (T * v.1, v.2) := by
  let L : (ℝ × Plane) →L[ℝ] (ℝ × Plane) :=
    (T • ContinuousLinearMap.fst ℝ ℝ Plane).prod (ContinuousLinearMap.snd ℝ ℝ Plane)
  have heq : normalizedScalar T P = P ∘ L := rfl
  rw [heq, ((hP.differentiable (by norm_num) (L p)).hasFDerivAt.comp p L.hasFDerivAt).fderiv]
  rfl

/-- The true normalized material rate has the full T factor, at every
time. The original physical field is arbitrary; no PDE identity is used. -/
theorem rate_normalized {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    (T : ℝ) (μ : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (t : ℝ) :
    SpaceTimeScalarTransport.rate (normalizedScalar T P) (Flow.normalizedDensity T μ)
      (Flow.normalizedVelocity T u) t = T * SpaceTimeScalarTransport.rate P μ u (T * t) := by
  unfold SpaceTimeScalarTransport.rate SpaceTimeScalarTransport.materialDensity
    SpaceTimeScalarTransport.differentialDensity SpaceTimeScalarTransport.materialDirection
  simp_rw [fderiv_normalizedScalar_apply hP]
  have heq (x : Plane) :
      (T * (1 : ℝ), Flow.normalizedVelocity T u t x) = T • ((1 : ℝ), u (T * t) x) := by
    simp only [Flow.normalizedVelocity, Prod.smul_mk, smul_eq_mul]
  simp_rw [heq, map_smul, Flow.normalizedDensity, smul_eq_mul]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

/-- Actual integrable FTC data give AC and the a.e. derivative on [0,T]. -/
theorem regularity_of_integral_equation {T : ℝ} (hT : 0 ≤ T)
    {m g : ℝ → ℝ} {m₀ : ℝ}
    (hg : Integrable g ((volume : Measure ℝ).restrict (Icc 0 T)))
    (heq : ∀ t ∈ Icc (0 : ℝ) T, m t = m₀ + ∫ s in 0..t, g s) :
    AbsolutelyContinuousOnInterval m 0 T ∧
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt m (g t) t := by
  have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hg
  have hc : (0 : ℝ) ∈ uIcc (0 : ℝ) T := by simp
  have hp := hint.absolutelyContinuousOnInterval_intervalIntegral hc
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => m₀) 0 T :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => m₀)).contDiffOn.absolutelyContinuousOnInterval
  refine ⟨absolutelyContinuousOnInterval_congr (hconst.add hp) ?_, ?_⟩
  · intro t ht
    exact (heq t (by simpa only [uIcc_of_le hT] using ht)).symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
      hint.ae_hasDerivAt_integral.filter_mono (ae_mono Measure.restrict_le_self)] with t ht hd
    have ht' : t ∈ uIcc (0 : ℝ) T := by
      simpa only [uIcc_of_le hT] using Ioo_subset_Icc_self ht
    apply ((hd ht' 0 hc).const_add m₀).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact heq s hs

/-- Actual original scalar transport on [0,T], obtained by a genuine
time change of the actual RLF. The derivative and integral are changed
back with their full T factors before any conclusion is asserted. -/
theorem moment_transport {T : ℝ} (hT : 0 < T)
    {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (SpaceTimeScalarTransport.rate P μ u) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AbsolutelyContinuousOnInterval (SpaceTimeScalarTransport.moment P μ) 0 T ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (SpaceTimeScalarTransport.moment P μ) (SpaceTimeScalarTransport.rate P μ u t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x : Plane => μ t x * P (t, x)) volume ∧
        SpaceTimeScalarTransport.moment P μ t = (∫ x : Plane, μ₀ x * P (0, x)) +
          ∫ s in 0..t, SpaceTimeScalarTransport.rate P μ u s := by
  let μn := Flow.normalizedDensity T μ
  let un := Flow.normalizedVelocity T u
  let Pn := normalizedScalar T P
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
  have hn := SpaceTimeScalarTransport.moment_transport (contDiff_normalizedScalar hP T)
    (hflow.normalize hT) (htransport.normalize hT) hμ₀ hc hμn hun (mul_nonneg hT.le hU) hspeedn
  have hni : IntervalIntegrable (SpaceTimeScalarTransport.rate Pn μn un) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hn.2.2.1
  have hscale (s : ℝ) : SpaceTimeScalarTransport.rate Pn μn un (T⁻¹ * s) =
      T * SpaceTimeScalarTransport.rate P μ u s := by
    rw [rate_normalized hP]
    congr 1
    have he : T * (T⁻¹ * s) = s := by rw [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
    rw [he]
  have hscaled : IntervalIntegrable (fun s => T * SpaceTimeScalarTransport.rate P μ u s) volume 0 T := by
    have hh := hni.comp_mul_left (c := T⁻¹)
    simpa only [hscale, div_inv_eq_mul, zero_mul, one_mul] using hh
  have hi : Integrable (SpaceTimeScalarTransport.rate P μ u) ((volume : Measure ℝ).restrict (Icc 0 T)) := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp
    simpa only [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul] using hscaled.const_mul T⁻¹
  have hFTC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      Integrable (fun x : Plane => μ t x * P (t, x)) volume ∧
        SpaceTimeScalarTransport.moment P μ t = (∫ x : Plane, μ₀ x * P (0, x)) +
          ∫ s in 0..t, SpaceTimeScalarTransport.rate P μ u s := by
    have ht' : t / T ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
    have hmul : T * (t / T) = t := by field_simp
    have hm := hn.2.2.2.2.2 (t / T) ht'
    have hprim : (∫ s in 0..t / T, SpaceTimeScalarTransport.rate Pn μn un s) =
        ∫ s in 0..t, SpaceTimeScalarTransport.rate P μ u s := by
      dsimp only [Pn, μn, un]
      simp_rw [rate_normalized hP]
      rw [intervalIntegral.integral_const_mul]
      change T • (∫ s in 0..t / T, SpaceTimeScalarTransport.rate P μ u (T * s)) = _
      simpa only [mul_zero, hmul] using
        intervalIntegral.smul_integral_comp_mul_left (SpaceTimeScalarTransport.rate P μ u) T
          (a := 0) (b := t / T)
    constructor
    · simpa only [μn, Pn, Flow.normalizedDensity, normalizedScalar, hmul] using hm.1
    · have hh := hm.2
      rw [hprim] at hh
      simpa only [SpaceTimeScalarTransport.moment, μn, Pn, Flow.normalizedDensity,
        normalizedScalar, hmul, mul_zero] using hh
  obtain ⟨hac, hd⟩ := regularity_of_integral_equation hT.le hi (fun t ht => (hFTC t ht).2)
  exact ⟨hi, hac, hd, hFTC⟩

end EulerLean.Patch.IntervalScalarTransport
