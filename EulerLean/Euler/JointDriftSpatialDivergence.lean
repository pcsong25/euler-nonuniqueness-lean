import EulerLean.Euler.JointDriftSmoothing
import EulerLean.Euler.RoughDivergenceMollification

/-! Spatial divergence of the SAME actual joint smoothing.
Auxiliary Sobolev-approximation ingredient for the theorem cited by source
Lemma6.4, printed PDF65–66.
The original weak-divergence packet is required only at almost every physical
time. No original continuity, derivative, trace or flow certificate is used. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.JointDriftSpatialDivergence
open Set Filter MeasureTheory ContinuousLinearMap JointDriftSmoothing
open scoped ENNReal Topology Convolution

private def WeakDiv (v : Plane → Plane) : Prop :=
  ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    Integrable (fun z : Plane => fderiv ℝ ψ z (v z)) volume ∧
      (∫ z : Plane, fderiv ℝ ψ z (v z)) = 0

private def spatialInclusion : Plane →L[ℝ] Spacetime :=
  (0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)

private def spatialTrace : (Spacetime →L[ℝ] Plane) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.apply ℝ Plane ((0 : ℝ), (1 : Plane))) +
    Complex.imCLM.comp (ContinuousLinearMap.apply ℝ Plane ((0 : ℝ), Complex.I))

private theorem spatialTrace_eq (J : Spacetime →L[ℝ] Plane) :
    spatialTrace J = LinearMap.trace ℝ Plane (J.comp spatialInclusion).toLinearMap := by
  rw [← VelocityMollification.traceMap_eq]
  rfl

private theorem spatialTrace_rankOne (ell : Spacetime →L[ℝ] ℝ) (v : Plane) :
    spatialTrace ((lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Spacetime ell v) =
      ell (0, v) := by
  rw [spatialTrace_eq]
  have he :
      ((lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Spacetime ell v).comp spatialInclusion =
      (lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Plane (ell.comp spatialInclusion) v := by
    ext w
    rfl
  rw [he, VelocityMollification.trace_derivative_integrand]
  rfl

private theorem kernel_section (n : ℕ) (s : ℝ)
    (hC : ContDiff ℝ (⊤ : ℕ∞) (JointDriftSmoothing.kernel n))
    (hSupport : tsupport (JointDriftSmoothing.kernel n) =
      Metric.closedBall (0 : Spacetime) (MollifierApproximation.radius n)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Plane => JointDriftSmoothing.kernel n (s, y)) ∧
      HasCompactSupport (fun y : Plane => JointDriftSmoothing.kernel n (s, y)) := by
  refine ⟨hC.comp (contDiff_const.prodMk contDiff_id), ?_⟩
  have hsub : tsupport (fun y : Plane => JointDriftSmoothing.kernel n (s, y)) ⊆
      Metric.closedBall (0 : Plane) (MollifierApproximation.radius n) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    have hz : (s, y) ∈ tsupport (JointDriftSmoothing.kernel n) := subset_tsupport _ hy
    rw [hSupport, Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_snd_le (s, y)).trans hz
  exact (isCompact_closedBall (0 : Plane) (MollifierApproximation.radius n)).of_isClosed_subset
    isClosed_closure hsub

private theorem zeroExtend_weakDiv {u : ℝ → Plane → Plane}
    (hdiv : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)), WeakDiv (u t)) :
    ∀ᵐ t ∂(volume : Measure ℝ), WeakDiv (fun y => zeroExtend u (t, y)) := by
  have hd : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Icc (0 : ℝ) 1 → WeakDiv (u t) :=
    (ae_restrict_iff' measurableSet_Icc).mp hdiv
  filter_upwards [hd] with t ht
  intro ψ hψ hcψ
  by_cases htime : t ∈ Icc (0 : ℝ) 1
  · have heq (y : Plane) : zeroExtend u (t, y) = u t y := by
      change slab.indicator (Function.uncurry u) (t, y) = _
      rw [indicator_of_mem (show (t, y) ∈ slab from ⟨htime, mem_univ _⟩)]
      rfl
    simpa only [heq] using ht htime ψ hψ hcψ
  · have heq (y : Plane) : zeroExtend u (t, y) = 0 := by
      change slab.indicator (Function.uncurry u) (t, y) = _
      exact indicator_of_notMem (fun h => htime h.1) _
    simp [heq]

private theorem kernel_slice_integral_zero (n : ℕ) (s : ℝ)
    (hC : ContDiff ℝ (⊤ : ℕ∞) (JointDriftSmoothing.kernel n))
    (hSupport : tsupport (JointDriftSmoothing.kernel n) =
      Metric.closedBall (0 : Spacetime) (MollifierApproximation.radius n))
    {v : Plane → Plane} (hv : WeakDiv v) (x : Plane) :
    (∫ y : Plane, fderiv ℝ (JointDriftSmoothing.kernel n) (s, y) (0, v (x - y))) = 0 := by
  let ρ : Plane → ℝ := fun y => JointDriftSmoothing.kernel n (s, y)
  obtain ⟨hρ, hcρ⟩ := kernel_section n s hC hSupport
  have hsection (y : Plane) : fderiv ℝ ρ y =
      (fderiv ℝ (JointDriftSmoothing.kernel n) (s, y)).comp spatialInclusion := by
    exact ((hC.differentiable (by simp)).differentiableAt.hasFDerivAt.comp y
      ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))).fderiv
  let ψ : Plane → ℝ := fun z => ρ (x - z)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hρ.comp (contDiff_const.sub contDiff_id)
  have hcψ : HasCompactSupport ψ := hcρ.comp_homeomorph (Homeomorph.subLeft x)
  have hdψ (z : Plane) : fderiv ℝ ψ z = -(fderiv ℝ ρ (x - z)) := by
    have hd : HasFDerivAt ψ
        ((fderiv ℝ ρ (x - z)).comp (0 - ContinuousLinearMap.id ℝ Plane)) z :=
      (hρ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp z
        ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))
    convert hd.fderiv using 1
    ext w
    simp
  have htest := (hv ψ hψ hcψ).2
  simp_rw [hdψ, neg_apply] at htest
  rw [integral_neg, neg_eq_zero] at htest
  have hz : (∫ y : Plane, fderiv ℝ ρ y (v (x - y))) = 0 := by
    calc
      _ = ∫ z : Plane, fderiv ℝ ρ (x - z) (v z) := by
        simpa only [sub_sub_self] using
          (integral_sub_left_eq_self (fun y : Plane => fderiv ℝ ρ y (v (x - y)))
            volume x).symm
      _ = 0 := htest
  convert hz using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change fderiv ℝ (JointDriftSmoothing.kernel n) (s, y) (0, v (x - y)) =
      fderiv ℝ ρ y (v (x - y))
    rw [hsection]
    rfl

private theorem spatial_trace_zero_at {u : ℝ → Plane → Plane}
    (hF : MemLp (zeroExtend u) ⊤ volume)
    (hdiv : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)), WeakDiv (u t))
    (n : ℕ)
    (hC : ContDiff ℝ (⊤ : ℕ∞) (JointDriftSmoothing.kernel n))
    (hc : HasCompactSupport (JointDriftSmoothing.kernel n))
    (hSupport : tsupport (JointDriftSmoothing.kernel n) =
      Metric.closedBall (0 : Spacetime) (MollifierApproximation.radius n))
    (t : ℝ) (x : Plane) :
    LinearMap.trace ℝ Plane
      (fderiv ℝ (fun y : Plane => smoothed u n (t, y)) x).toLinearMap = 0 := by
  let J : Spacetime → (Spacetime →L[ℝ] Plane) := fun y =>
    (lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Spacetime
      (fderiv ℝ (JointDriftSmoothing.kernel n) y) (zeroExtend u ((t, x) - y))
  have hI : Integrable J volume :=
    (hc.fderiv ℝ).convolutionExists_left
      (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
      ((lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Spacetime)
      (hC.continuous_fderiv (by simp)) (hF.locallyIntegrable le_top) (t, x)
  have hFull : HasFDerivAt (smoothed u n) (∫ y : Spacetime, J y) (t, x) :=
    hc.hasFDerivAt_convolution_left
      (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
      (lsmul ℝ ℝ) (hC.of_le (by simp)) (hF.locallyIntegrable le_top) (t, x)
  have hSection : HasFDerivAt (fun y : Plane => smoothed u n (t, y))
      ((∫ y : Spacetime, J y).comp spatialInclusion) x :=
    hFull.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have hTrace : LinearMap.trace ℝ Plane
      (fderiv ℝ (fun y : Plane => smoothed u n (t, y)) x).toLinearMap =
      ∫ y : Spacetime, fderiv ℝ (JointDriftSmoothing.kernel n) y
        (0, zeroExtend u ((t, x) - y)) := by
    rw [hSection.fderiv, ← spatialTrace_eq, ← spatialTrace.integral_comp_comm hI]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => spatialTrace_rankOne _ _
  have hScalar : Integrable (fun y : Spacetime =>
      fderiv ℝ (JointDriftSmoothing.kernel n) y (0, zeroExtend u ((t, x) - y))) volume := by
    convert spatialTrace.integrable_comp hI using 1
    ext y
    exact (spatialTrace_rankOne _ _).symm
  have hd : ∀ᵐ s ∂(volume : Measure ℝ),
      WeakDiv (fun y => zeroExtend u (t - s, y)) :=
    ((volume : Measure ℝ).measurePreserving_sub_left t).quasiMeasurePreserving.ae
      (zeroExtend_weakDiv hdiv)
  rw [hTrace]
  change (∫ y : Spacetime, fderiv ℝ (JointDriftSmoothing.kernel n) y
    (0, zeroExtend u ((t, x) - y)) ∂((volume : Measure ℝ).prod (volume : Measure Plane))) = 0
  rw [integral_prod _ hScalar]
  apply integral_eq_zero_of_ae
  filter_upwards [hd] with s hs
  exact kernel_slice_integral_zero n s hC hSupport hs x

theorem joint_spatial_trace_zero {u : ℝ → Plane → Plane} {U : ℝ} (hU : 0 ≤ U)
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hspeed : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume),
      ‖u z.1 z.2‖ ≤ U)
    (hdiv : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        Integrable (fun z : Plane => fderiv ℝ ψ z (u t z)) volume ∧
          (∫ z : Plane, fderiv ℝ ψ z (u t z)) = 0) :
    ∀ (n : ℕ) (t : ℝ) (x : Plane), LinearMap.trace ℝ Plane
      (fderiv ℝ (fun y : Plane => smoothed u n (t, y)) x).toLinearMap = 0 := by
  obtain ⟨hF, hKernel, _⟩ := joint_smoothing hU hu hspeed
  intro n t x
  exact spatial_trace_zero_at hF hdiv n (hKernel n).1 (hKernel n).2.1
    (hKernel n).2.2.2.2.2.1 t x

end EulerLean.Euler.JointDriftSpatialDivergence
