import EulerLean.Euler.JointDriftSpatialDivergence
import EulerLean.Euler.MollifiedWeakGradient
import EulerLean.Euler.FlowPathCosts

/-!
# Spatial weak Jacobian of the same joint smoothing

Auxiliary Sobolev-approximation ingredient for the flow theorem cited by
source Lemma6.4, printed PDF65–66. The original a.e.-time entire weak-Jacobian
packet and L1-time/global-Lq-space norm give the actual zero-extended operator
convolution and its true spatial derivative. No continuity, local-integrability
or output-derivative certificate is input. A uniform mixed-norm estimate,
convergence and rough flow existence are separate obligations.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.JointDriftWeakJacobian
open Set Filter MeasureTheory ContinuousLinearMap JointDriftSmoothing
open scoped ENNReal Topology Convolution

def extendedJacobian (J : ℝ → Plane → Plane →L[ℝ] Plane) :
    Spacetime → Plane →L[ℝ] Plane := slab.indicator (Function.uncurry J)

theorem extendedJacobian_apply {J : ℝ → Plane → Plane →L[ℝ] Plane}
    (t : ℝ) (x : Plane) :
    extendedJacobian J (t, x) = (Icc (0 : ℝ) 1).indicator (fun t => J t x) t := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem ht]
    exact indicator_of_mem (show (t, x) ∈ slab from ⟨ht, mem_univ _⟩) _
  · rw [indicator_of_notMem ht]
    exact indicator_of_notMem (fun h => ht h.1) _

theorem extendedJacobian_data {J : ℝ → Plane → Plane →L[ℝ] Plane} {q : ℝ}
    (hJm : AEStronglyMeasurable (Function.uncurry J)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hJq : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      MemLp (J t) (ENNReal.ofReal q) volume)
    (hNI : Integrable (fun t => (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal)
      ((volume : Measure ℝ).restrict (Icc 0 1))) :
    AEStronglyMeasurable (extendedJacobian J) volume ∧
    (∀ᵐ t ∂(volume : Measure ℝ),
      MemLp (fun x => extendedJacobian J (t, x)) (ENNReal.ofReal q) volume) ∧
    Integrable (fun t => (eLpNorm (fun x => extendedJacobian J (t, x))
      (ENNReal.ofReal q) volume).toReal) volume ∧
    (∫ t : ℝ, (eLpNorm (fun x => extendedJacobian J (t, x))
      (ENNReal.ofReal q) volume).toReal) =
      ∫ t in Icc (0 : ℝ) 1, (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal := by
  have hm : (volume : Measure Spacetime).restrict slab =
      ((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane) :=
    (Measure.restrict_prod_eq_prod_univ (μ := (volume : Measure ℝ))
      (ν := (volume : Measure Plane)) (Icc (0 : ℝ) 1)).symm
  have he : AEStronglyMeasurable (extendedJacobian J) (volume : Measure Spacetime) := by
    apply (aestronglyMeasurable_indicator_iff (show MeasurableSet slab from
      measurableSet_Icc.prod MeasurableSet.univ)).mpr
    rw [hm]
    exact hJm
  have hq : ∀ᵐ t ∂(volume : Measure ℝ),
      MemLp (fun x => extendedJacobian J (t, x)) (ENNReal.ofReal q) volume := by
    have hi := (ae_restrict_iff' measurableSet_Icc).mp hJq
    filter_upwards [hi] with t ht
    by_cases htime : t ∈ Icc (0 : ℝ) 1
    · simpa only [extendedJacobian_apply, indicator_of_mem htime] using ht htime
    · simpa only [extendedJacobian_apply, indicator_of_notMem htime] using
        (MemLp.zero' (α := Plane) (ε := Plane →L[ℝ] Plane)
          (p := ENNReal.ofReal q) (μ := volume))
  have hnorm : (fun t => (eLpNorm (fun x => extendedJacobian J (t, x))
      (ENNReal.ofReal q) volume).toReal) = (Icc (0 : ℝ) 1).indicator
      (fun t => (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal) := by
    funext t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · simp only [extendedJacobian_apply, indicator_of_mem ht]
    · simp only [extendedJacobian_apply, indicator_of_notMem ht]
      change (eLpNorm (0 : Plane → (Plane →L[ℝ] Plane)) (ENNReal.ofReal q) volume).toReal = 0
      rw [eLpNorm_zero (α := Plane) (ε := Plane →L[ℝ] Plane)
        (p := ENNReal.ofReal q) (μ := volume)]
      rfl
  refine ⟨he, hq, ?_, ?_⟩
  · rw [hnorm]
    exact (integrable_indicator_iff measurableSet_Icc).mpr hNI
  · rw [hnorm, integral_indicator measurableSet_Icc]

private theorem extendedJacobian_locallyIntegrable {J : ℝ → Plane → Plane →L[ℝ] Plane}
    {q : ℝ} (hq : 1 < q)
    (hJm : AEStronglyMeasurable (extendedJacobian J) volume)
    (hJq : ∀ᵐ t ∂(volume : Measure ℝ),
      MemLp (fun x => extendedJacobian J (t, x)) (ENNReal.ofReal q) volume)
    (hNI : Integrable (fun t => (eLpNorm (fun x => extendedJacobian J (t, x))
      (ENNReal.ofReal q) volume).toReal) volume) :
    LocallyIntegrable (extendedJacobian J) volume := by
  have h1q : 1 ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq.le
  have hCylinder (R : ℝ) : IntegrableOn (extendedJacobian J)
      (univ ×ˢ Metric.ball (0 : Plane) R) volume := by
    let ν : Measure Plane := volume.restrict (Metric.ball (0 : Plane) R)
    have hmeasure : (volume : Measure ℝ).prod ν =
        (volume : Measure Spacetime).restrict (univ ×ˢ Metric.ball (0 : Plane) R) := by
      dsimp only [ν]
      rw [Measure.volume_eq_prod ℝ Plane, ← Measure.prod_restrict, Measure.restrict_univ]
    have hm : AEStronglyMeasurable (extendedJacobian J) ((volume : Measure ℝ).prod ν) := by
      rw [hmeasure]
      exact hJm.restrict
    rw [IntegrableOn, ← hmeasure]
    apply (integrable_prod_iff hm).mpr
    refine ⟨?_, ?_⟩
    · filter_upwards [hJq] with t ht
      have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_ne_top
      exact (ht.restrict _).integrable h1q
    · apply (hNI.mul_const (FlowPathCosts.ballFactor q R)).mono' hm.norm.integral_prod_right'
      filter_upwards [hJq] with t ht
      have hb := (FlowPathCosts.integral_norm_ball_le hq ht.norm R).2
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simpa only [Real.norm_of_nonneg (norm_nonneg _), eLpNorm_norm, mul_comm] using hb
  intro z
  refine ⟨univ ×ˢ Metric.ball (0 : Plane) (‖z.2‖ + 1), ?_, hCylinder _⟩
  apply prod_mem_nhds (Filter.univ_mem)
  apply Metric.isOpen_ball.mem_nhds
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_add_one _

private theorem extendedJacobian_weak {u : ℝ → Plane → Plane}
    {J : ℝ → Plane → Plane →L[ℝ] Plane}
    (hweak : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      CanonicalWeakGradient.IsWeakJacobian (u t) (J t)) :
    ∀ᵐ t ∂(volume : Measure ℝ), CanonicalWeakGradient.IsWeakJacobian
      (fun x => zeroExtend u (t, x)) (fun x => extendedJacobian J (t, x)) := by
  have hw := (ae_restrict_iff' measurableSet_Icc).mp hweak
  filter_upwards [hw] with t ht
  by_cases htime : t ∈ Icc (0 : ℝ) 1
  · have heU : (fun x => zeroExtend u (t, x)) = u t := by
      funext x
      exact indicator_of_mem (show (t, x) ∈ slab from ⟨htime, mem_univ _⟩) _
    have heJ : (fun x => extendedJacobian J (t, x)) = J t := by
      funext x
      rw [extendedJacobian_apply, indicator_of_mem htime]
    rw [heU, heJ]
    exact ht htime
  · have heU : (fun x => zeroExtend u (t, x)) = 0 := by
      funext x
      exact indicator_of_notMem (fun h => htime h.1) _
    have heJ : (fun x => extendedJacobian J (t, x)) = 0 := by
      funext x
      rw [extendedJacobian_apply, indicator_of_notMem htime]
      rfl
    rw [heU, heJ]
    intro ψ hψ hcψ v
    simp

private def spatialInclusion : Plane →L[ℝ] Spacetime :=
  (0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)

private theorem kernel_section (n : ℕ) (s : ℝ)
    (hC : ContDiff ℝ (⊤ : ℕ∞) (JointDriftSmoothing.kernel n))
    (hc : HasCompactSupport (JointDriftSmoothing.kernel n)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Plane => JointDriftSmoothing.kernel n (s, y)) ∧
      HasCompactSupport (fun y : Plane => JointDriftSmoothing.kernel n (s, y)) := by
  refine ⟨hC.comp (contDiff_const.prodMk contDiff_id), ?_⟩
  refine hc.comp_isClosedEmbedding ⟨isEmbedding_prodMkRight s, ?_⟩
  rw [show Set.range (Prod.mk s : Plane → Spacetime) = {s} ×ˢ univ by
    simp only [Set.singleton_prod, Set.image_univ]]
  exact isClosed_singleton.prod isClosed_univ

private theorem kernel_slice_weak_identity (n : ℕ) (s : ℝ)
    (hC : ContDiff ℝ (⊤ : ℕ∞) (JointDriftSmoothing.kernel n))
    (hc : HasCompactSupport (JointDriftSmoothing.kernel n))
    {w : Plane → Plane} {W : Plane → Plane →L[ℝ] Plane}
    (hw : CanonicalWeakGradient.IsWeakJacobian w W) (x v : Plane) :
    (∫ y : Plane, fderiv ℝ (JointDriftSmoothing.kernel n) (s, y) (0, v) • w (x - y)) =
      ∫ y : Plane, JointDriftSmoothing.kernel n (s, y) • W (x - y) v := by
  let ρ : Plane → ℝ := fun y => JointDriftSmoothing.kernel n (s, y)
  obtain ⟨hρ, hcρ⟩ := kernel_section n s hC hc
  have hd (y : Plane) : fderiv ℝ ρ y v =
      fderiv ℝ (JointDriftSmoothing.kernel n) (s, y) (0, v) := by
    have he := ((hC.differentiable (by simp)).differentiableAt.hasFDerivAt.comp y
      ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))).fderiv
    exact congrArg (fun A : Plane →L[ℝ] ℝ => A v) he
  have heq := (MollifiedWeakGradient.reflected_weak_identity hw hρ hcρ x v).2.2
  change (∫ y : Plane, ρ (x - y) • W y v) =
    ∫ y : Plane, fderiv ℝ ρ (x - y) v • w y at heq
  simp_rw [hd] at heq
  calc
    _ = ∫ z : Plane, fderiv ℝ (JointDriftSmoothing.kernel n) (s, x - z) (0, v) • w z := by
      simpa only [sub_sub_self] using
        (integral_sub_left_eq_self
          (fun y : Plane => fderiv ℝ (JointDriftSmoothing.kernel n) (s, y) (0, v) • w (x - y))
          volume x).symm
    _ = ∫ z : Plane, ρ (x - z) • W z v := heq.symm
    _ = _ := by
      simpa only [sub_sub_self] using
        (integral_sub_left_eq_self
          (fun y : Plane => ρ y • W (x - y) v) volume x)

private theorem spatial_fderiv_eq_at {u : ℝ → Plane → Plane}
    {J : ℝ → Plane → Plane →L[ℝ] Plane}
    (hF : MemLp (zeroExtend u) ⊤ volume)
    (hJ : LocallyIntegrable (extendedJacobian J) volume)
    (hweak : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      CanonicalWeakGradient.IsWeakJacobian (u t) (J t))
    (n : ℕ) (hC : ContDiff ℝ (⊤ : ℕ∞) (JointDriftSmoothing.kernel n))
    (hc : HasCompactSupport (JointDriftSmoothing.kernel n)) (t : ℝ) (x : Plane) :
    fderiv ℝ (fun y : Plane => smoothed u n (t, y)) x =
      (JointDriftSmoothing.kernel n ⋆[lsmul ℝ ℝ, volume] extendedJacobian J) (t, x) := by
  let A : Spacetime → (Spacetime →L[ℝ] Plane) := fun y =>
    (lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Spacetime
      (fderiv ℝ (JointDriftSmoothing.kernel n) y) (zeroExtend u ((t, x) - y))
  let B : Spacetime → (Plane →L[ℝ] Plane) := fun y =>
    JointDriftSmoothing.kernel n y • extendedJacobian J ((t, x) - y)
  have hIA : Integrable A volume :=
    (hc.fderiv ℝ).convolutionExists_left
      (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
      ((lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Spacetime)
      (hC.continuous_fderiv (by simp)) (hF.locallyIntegrable le_top) (t, x)
  have hIB : Integrable B volume := hc.convolutionExists_left
    (μ := (volume : Measure ℝ).prod (volume : Measure Plane)) (lsmul ℝ ℝ) hC.continuous hJ (t, x)
  have hFull : HasFDerivAt (smoothed u n) (∫ y : Spacetime, A y) (t, x) :=
    hc.hasFDerivAt_convolution_left
      (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
      (lsmul ℝ ℝ) (hC.of_le (by simp)) (hF.locallyIntegrable le_top) (t, x)
  have hSection : HasFDerivAt (fun y : Plane => smoothed u n (t, y))
      ((∫ y : Spacetime, A y).comp spatialInclusion) x :=
    hFull.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have hw : ∀ᵐ s ∂(volume : Measure ℝ), CanonicalWeakGradient.IsWeakJacobian
      (fun y => zeroExtend u (t - s, y)) (fun y => extendedJacobian J (t - s, y)) :=
    ((volume : Measure ℝ).measurePreserving_sub_left t).quasiMeasurePreserving.ae
      (extendedJacobian_weak hweak)
  rw [hSection.fderiv]
  ext v
  change (∫ y : Spacetime, A y) (spatialInclusion v) = (∫ y : Spacetime, B y) v
  have hIAv : Integrable (fun y => A y (spatialInclusion v)) volume :=
    (ContinuousLinearMap.apply ℝ Plane (spatialInclusion v)).integrable_comp hIA
  have hIBv : Integrable (fun y => B y v) volume :=
    (ContinuousLinearMap.apply ℝ Plane v).integrable_comp hIB
  rw [ContinuousLinearMap.integral_apply hIA, ContinuousLinearMap.integral_apply hIB]
  change (∫ y : Spacetime, A y (spatialInclusion v)
    ∂((volume : Measure ℝ).prod (volume : Measure Plane))) =
      ∫ y : Spacetime, B y v ∂((volume : Measure ℝ).prod (volume : Measure Plane))
  rw [integral_prod _ hIAv, integral_prod _ hIBv]
  apply integral_congr_ae
  filter_upwards [hw] with s hs
  exact kernel_slice_weak_identity n s hC hc hs x v

/-! Closed original-data application. The local integrability and both true
operator rows used above are derived here, not accepted as field certificates.
This is only the derivative identity; no mixed-norm estimate is asserted. -/
theorem joint_spatial_fderiv {u : ℝ → Plane → Plane}
    {J : ℝ → Plane → Plane →L[ℝ] Plane} {U q : ℝ}
    (hU : 0 ≤ U) (hq : 1 < q)
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hspeed : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume),
      ‖u z.1 z.2‖ ≤ U)
    (hJm : AEStronglyMeasurable (Function.uncurry J)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hWeakLp : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      CanonicalWeakGradient.IsWeakJacobian (u t) (J t) ∧
        MemLp (J t) (ENNReal.ofReal q) volume)
    (hNI : Integrable (fun t => (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal)
      ((volume : Measure ℝ).restrict (Icc 0 1))) :
    AEStronglyMeasurable (extendedJacobian J) volume ∧
    (∀ᵐ t ∂(volume : Measure ℝ),
      MemLp (fun x => extendedJacobian J (t, x)) (ENNReal.ofReal q) volume) ∧
    Integrable (fun t => (eLpNorm (fun x => extendedJacobian J (t, x))
      (ENNReal.ofReal q) volume).toReal) volume ∧
    (∫ t : ℝ, (eLpNorm (fun x => extendedJacobian J (t, x))
      (ENNReal.ofReal q) volume).toReal) =
      ∫ t in Icc (0 : ℝ) 1, (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal ∧
    LocallyIntegrable (extendedJacobian J) volume ∧
    ∀ (n : ℕ) (t : ℝ) (x : Plane),
      Integrable (fun y : Spacetime =>
        JointDriftSmoothing.kernel n y • extendedJacobian J ((t, x) - y)) volume ∧
      HasFDerivAt (fun y : Plane => smoothed u n (t, y))
        ((JointDriftSmoothing.kernel n ⋆[lsmul ℝ ℝ, volume] extendedJacobian J) (t, x)) x ∧
      fderiv ℝ (fun y : Plane => smoothed u n (t, y)) x =
        (JointDriftSmoothing.kernel n ⋆[lsmul ℝ ℝ, volume] extendedJacobian J) (t, x) := by
  have hWeak : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      CanonicalWeakGradient.IsWeakJacobian (u t) (J t) := hWeakLp.mono fun _ ht => ht.1
  have hLp : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      MemLp (J t) (ENNReal.ofReal q) volume := hWeakLp.mono fun _ ht => ht.2
  have hData := extendedJacobian_data hJm hLp hNI
  have hLocal := extendedJacobian_locallyIntegrable hq hData.1 hData.2.1 hData.2.2.1
  have hSmooth := JointDriftSmoothing.joint_smoothing hU hu hspeed
  refine ⟨hData.1, hData.2.1, hData.2.2.1, hData.2.2.2, hLocal, ?_⟩
  intro n t x
  have hKernel := hSmooth.2.1 n
  have hIntegral : Integrable (fun y : Spacetime =>
      JointDriftSmoothing.kernel n y • extendedJacobian J ((t, x) - y)) volume :=
    hKernel.2.1.convolutionExists_left
      (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
      (lsmul ℝ ℝ) hKernel.1.continuous hLocal (t, x)
  have hEq := spatial_fderiv_eq_at hSmooth.1 hLocal hWeak n hKernel.1 hKernel.2.1 t x
  have hC : ContDiff ℝ (⊤ : ℕ∞) (fun y : Plane => smoothed u n (t, y)) :=
    hKernel.2.2.2.2.2.2.1.comp (contDiff_const.prodMk contDiff_id)
  have hD : HasFDerivAt (fun y : Plane => smoothed u n (t, y))
      (fderiv ℝ (fun y : Plane => smoothed u n (t, y)) x) x :=
    (hC.differentiable (by simp)).differentiableAt.hasFDerivAt
  exact ⟨hIntegral, hEq ▸ hD, hEq⟩

end EulerLean.Euler.JointDriftWeakJacobian
