import EulerLean.Euler.RegularizedKernel
import EulerLean.Euler.RegularizedConvolution
import EulerLean.Euler.RegularizedFlowLabels
import EulerLean.Euler.CompactLabelTransport
import EulerLean.Euler.ContinuousTransport

/-!
# Concrete self-consistent regularized transport

One compactly supported real L¹∩L∞ datum determines a closed-ball label space
before every regularization index. The actual smooth kernels, the proved
Volterra interaction construction and the genuine whole-plane smooth flows
produce the configurations below. Exact transport and change of variables
prove the self-consistent regularized convolution identity. All norms and
finite-p strong continuity concern the same transported representative.

The actual unchanged initial L¹+L∞ norms give speed, Osgood and canonical
approximation bounds independent of the regularization index. This is a
regularized construction: it asserts no singular Euler momentum equation,
limit evolution or nonuniqueness theorem.
-/

noncomputable section

namespace EulerLean.Euler.RegularizedEuler

open Set Filter MeasureTheory CompactLabelTransport
open scoped ENNReal NNReal Convolution Topology

def initialNorm (w₀ : Plane → ℝ) : ℝ :=
  (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ ⊤ volume).toReal

theorem initialNorm_nonneg (w₀ : Plane → ℝ) : 0 ≤ initialNorm w₀ :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

def kernelL (n : ℕ) : ℝ≥0 :=
  Real.toNNReal (RegularizedKernel.derivativeBound (MollifierApproximation.mollifier n))

theorem kernel_lipschitz (n : ℕ) :
    LipschitzWith (kernelL n) (RegularizedKernel.kernelSequence n) :=
  (RegularizedKernel.sequence_isC1FieldOn n 0 1).lipschitzWith (t := 0) (by norm_num)

/-- The actual continuous-map interaction operator. Its only proof parameter
is the given initial L¹ membership; the concrete kernel hypotheses are proved. -/
def configurationForce (n : ℕ) (R : ℝ) (w₀ : Plane → ℝ) (hw₁ : MemLp w₀ 1 volume) :
    C(Labels R, Plane) → C(Labels R, Plane) :=
  RegularizedLagrangianField.interactionForce
    (integrable_weight (memLp_one_iff_integrable.mp hw₁)) (kernel_lipschitz n)
    (RegularizedKernel.norm_kernelSequence_le n)

theorem continuous_configurationForce (n : ℕ) (R : ℝ) (w₀ : Plane → ℝ) (hw₁ : MemLp w₀ 1 volume) :
    Continuous (configurationForce n R w₀ hw₁) :=
  (RegularizedLagrangianField.lipschitzWith_interactionForce
    (integrable_weight (memLp_one_iff_integrable.mp hw₁)) (kernel_lipschitz n)
    (RegularizedKernel.norm_kernelSequence_le n)).continuous

def velocity (n : ℕ) (R : ℝ) (w₀ : Plane → ℝ) (X : ℝ → C(Labels R, Plane)) :
    ℝ → Plane → Plane :=
  RegularizedVelocityFlow.velocity (RegularizedKernel.kernelSequence n)
    (weight R w₀) (labelMeasure R) X

def forward (n : ℕ) (R : ℝ) (w₀ : Plane → ℝ) (X : ℝ → C(Labels R, Plane)) :
    ℝ → Plane → Plane := SmoothRegularFlow.forward (velocity n R w₀ X)

def inverse (n : ℕ) (R : ℝ) (w₀ : Plane → ℝ) (X : ℝ → C(Labels R, Plane)) :
    ℝ → Plane → Plane := SmoothRegularFlow.inverse (velocity n R w₀ X)

def vorticity (n : ℕ) (R : ℝ) (w₀ : Plane → ℝ) (X : ℝ → C(Labels R, Plane)) :
    ℝ → Plane → ℝ := transported w₀ (inverse n R w₀ X)

/-- A transparent package of proved conclusions for the concrete kernel
and actual compact-label configuration. It is constructed below from only
the initial datum assumptions, rather than assumed as an existence oracle. -/
structure Conclusion (w₀ : Plane → ℝ) (hw₁ : MemLp w₀ 1 volume)
    (n : ℕ) (R : ℝ) (X : ℝ → C(Labels R, Plane)) : Prop where
  configuration_continuous : Continuous X
  configuration_initial : X 0 = initialConfiguration R
  configuration_ac : AbsolutelyContinuousOnInterval X 0 1
  configuration_ode : ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivAt X (configurationForce n R w₀ hw₁ (X t)) t
  configuration_derivative_continuous : Continuous (fun t => configurationForce n R w₀ hw₁ (X t))
  configuration_integral : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    IntervalIntegrable (fun r => configurationForce n R w₀ hw₁ (X r)) volume s t ∧
      X t = X s + ∫ r in s..t, configurationForce n R w₀ hw₁ (X r)
  configuration_speed : ∀ t ∈ Icc (0 : ℝ) 1,
    ‖configurationForce n R w₀ hw₁ (X t)‖ ≤ (2 * Real.pi + 1) * initialNorm w₀
  configuration_displacement : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖X t - X s‖ ≤ (2 * Real.pi + 1) * initialNorm w₀ * |t - s|
  label_ode : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : Labels R,
    Integrable (fun d : Labels R => weight R w₀ d •
      RegularizedKernel.kernelSequence n (X t c - X t d)) (labelMeasure R) ∧
    HasDerivAt (fun s => X s c) (∫ d : Labels R, weight R w₀ d •
      RegularizedKernel.kernelSequence n (X t c - X t d) ∂labelMeasure R) t
  regularFlow : Flow.IsInvertibleRegularLagrangianFlow (velocity n R w₀ X)
    (forward n R w₀ X) (inverse n R w₀ X)
  label_agreement : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : Labels R, X t c = forward n R w₀ X t c
  velocity_continuous : Continuous (Function.uncurry (velocity n R w₀ X))
  forward_continuous : Continuous (fun p : Icc (0 : ℝ) 1 × Plane => forward n R w₀ X p.1 p.2)
  inverse_continuous : Continuous (fun p : Icc (0 : ℝ) 1 × Plane => inverse n R w₀ X p.1 p.2)
  exact_transport : Flow.ExactTransport (vorticity n R w₀ X) w₀ (forward n R w₀ X)
  initial_vorticity : vorticity n R w₀ X 0 = w₀
  memLp_top : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (vorticity n R w₀ X t) ⊤ volume
  norms : ∀ p : ℝ≥0∞, ∀ t ∈ Icc (0 : ℝ) 1,
    eLpNorm (vorticity n R w₀ X t) p volume = eLpNorm w₀ p volume
  strongLp : ∀ (p : ℝ≥0∞) (hp : 1 ≤ p), p ≠ ⊤ → StrongLpPath (vorticity n R w₀ X) p hp volume
  self_consistent : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane,
    Integrable (fun z : Plane => vorticity n R w₀ X t z •
      RegularizedKernel.kernelSequence n (x - z)) volume ∧
    velocity n R w₀ X t x =
      ((vorticity n R w₀ X t) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        RegularizedKernel.kernelSequence n) x
  mollification : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane,
    velocity n R w₀ X t x = VelocityMollification.velocity (MollifierApproximation.mollifier n)
      (fun s => canonicalVelocity (vorticity n R w₀ X s)) t x
  speed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane,
    ‖velocity n R w₀ X t x‖ ≤ (2 * Real.pi + 1) * initialNorm w₀
  osgood : ∀ A : ℝ, 1 ≤ A → ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : Plane, ‖x - y‖ ≤ A →
    ‖velocity n R w₀ X t x - velocity n R w₀ X t y‖ ≤
      ((28 * Real.pi + 8) * initialNorm w₀) * Osgood.osgoodModulus A ‖x - y‖
  canonical_error : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane,
    ‖velocity n R w₀ X t x - canonicalVelocity (vorticity n R w₀ X t) x‖ ≤
      ((28 * Real.pi + 8) * initialNorm w₀) *
        Osgood.osgoodModulus 1 (MollifierApproximation.radius n)

/-- The actual kernel instance discharges all smooth bounded-derivative
hypotheses of the regularized label/flow construction. -/
theorem exists_on_label_ball {w₀ : Plane → ℝ}
    (hw₁ : MemLp w₀ 1 volume) (hwTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) R → w₀ x = 0)
    (n : ℕ) : ∃ X : ℝ → C(Labels R, Plane), Conclusion w₀ hw₁ n R X := by
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hkernel := RegularizedKernel.sequence_isC1FieldOn n 0 1
  let L : ℝ≥0 := kernelL n
  let B : ℝ := RegularizedKernel.scalarBound (MollifierApproximation.mollifier n)
  have hd (z : Plane) : HasFDerivAt (RegularizedKernel.kernelSequence n)
      (RegularizedKernel.gradientSequence n z) z := hkernel.hasFDerivAt 0 hzero z
  have hD : Continuous (RegularizedKernel.gradientSequence n) :=
    RegularizedKernel.continuous_gradient (MollifierApproximation.contDiff_mollifier n)
      (MollifierApproximation.hasCompactSupport_mollifier n)
  have hL (z : Plane) : ‖RegularizedKernel.gradientSequence n z‖ ≤ L := hkernel.norm_le 0 hzero z
  have hB (z : Plane) : ‖RegularizedKernel.kernelSequence n z‖ ≤ B :=
    RegularizedKernel.norm_kernelSequence_le n z
  have hw : Integrable (weight R w₀) (labelMeasure R) :=
    integrable_weight (memLp_one_iff_integrable.mp hw₁)
  obtain ⟨X, hX, hinit, hAC, hconfig, hlabels, hIE⟩ :=
    RegularizedLagrangianField.exists_integral_trajectory hw (kernel_lipschitz n) hB
      ⟨0, hzero⟩ (initialConfiguration R)
  have hflow := RegularizedVelocityFlow.isInvertibleRegularLagrangianFlow hw hd hD hL hB
    (RegularizedKernel.trace_gradientSequence_eq_zero n) hX
  have hC1 := RegularizedVelocityFlow.isC1FieldOn hw hd hD hL hB hX 0 1
  have hforward : Continuous (fun p : Icc (0 : ℝ) 1 × Plane => forward n R w₀ X p.1 p.2) :=
    RegularizedVelocityFlow.continuous_forward hw hd hD hL hB hX
  have hinverse : Continuous (fun p : Icc (0 : ℝ) 1 × Plane => inverse n R w₀ X p.1 p.2) :=
    RegularizedVelocityFlow.continuous_inverse hw hd hD hL hB hX
  have hlabelAgreement : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : Labels R,
      X t c = forward n R w₀ X t c := by
    intro t ht c
    simpa only [hinit, initialConfiguration_apply, forward, velocity, SmoothRegularFlow.forward] using
      RegularizedVelocityFlow.label_eq_flowOn hw hd hD hL hB hX hconfig hzero ht c
  have htransport : Flow.ExactTransport (vorticity n R w₀ X) w₀ (forward n R w₀ X) :=
    exactTransport (fun t ht => hflow.inverse_at t ht)
  have hinitial : vorticity n R w₀ X 0 = w₀ :=
    transported_initial (fun x => hC1.isLipschitzFieldOn.flowOn_self hzero x)
  have hmem₀ (p : ℝ≥0∞) : MemLp w₀ p volume :=
    hwTop.mono_exponent_of_measure_support_ne_top hsupport measure_closedBall_lt_top.ne le_top
  have hmem (p : ℝ≥0∞) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      MemLp (vorticity n R w₀ X t) p volume :=
    (hmem₀ p).comp_measurePreserving (hflow.inverse_at t ht).inverse_measurePreserving
  have hnorm (p : ℝ≥0∞) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      eLpNorm (vorticity n R w₀ X t) p volume = eLpNorm w₀ p volume :=
    eLpNorm_comp_measurePreserving hw₁.aestronglyMeasurable
      (hflow.inverse_at t ht).inverse_measurePreserving
  have hstrong (p : ℝ≥0∞) (hp : 1 ≤ p) (hpf : p ≠ ⊤) :
      StrongLpPath (vorticity n R w₀ X) p hp volume :=
    strongLpPath_inverse_transport hflow hinverse hp hpf (hmem₀ p)
  have hself := velocity_eq_convolution_of_regularFlow
    (memLp_one_iff_integrable.mp hw₁) (Eventually.of_forall hsupport) hflow hlabelAgreement
    (RegularizedVelocityFlow.lipschitzWith_kernel hd hL) hB
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) : velocity n R w₀ X t x =
      RegularizedConvolution.velocity (MollifierApproximation.mollifier n) (vorticity n R w₀ X t) x :=
    (hself t ht x).2
  have hM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (eLpNorm (vorticity n R w₀ X t) 1 volume).toReal +
        (eLpNorm (vorticity n R w₀ X t) ⊤ volume).toReal ≤ initialNorm w₀ := by
    rw [hnorm 1 t ht, hnorm ⊤ t ht]
    exact le_rfl
  have hspeed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
      ‖velocity n R w₀ X t x‖ ≤ (2 * Real.pi + 1) * initialNorm w₀ := by
    rw [heq t ht x]
    exact RegularizedConvolution.norm_sequence_velocity_le (hmem 1 t ht) (hmem ⊤ t ht) (hM t ht) n x
  have hconfigSpeed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖configurationForce n R w₀ hw₁ (X t)‖ ≤ (2 * Real.pi + 1) * initialNorm w₀ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg (by positivity) (initialNorm_nonneg w₀))).mpr
    intro c
    exact hspeed t ht (X t c)
  have hdisplacement (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖X t - X s‖ ≤ (2 * Real.pi + 1) * initialNorm w₀ * |t - s| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr => (hconfig r hr).hasDerivWithinAt) (fun r hr => hconfigSpeed r hr) hs ht
  refine ⟨X, ⟨hX, hinit, hAC, hconfig, (continuous_configurationForce n R w₀ hw₁).comp hX,
    hIE, hconfigSpeed, hdisplacement, hlabels, hflow, hlabelAgreement,
    RegularizedVelocityFlow.continuous_velocity hw hd hL hB hX,
    hforward, hinverse, htransport, hinitial, hmem ⊤, hnorm, hstrong, hself, ?_, hspeed, ?_, ?_⟩⟩
  · intro t ht x
    exact (heq t ht x).trans
      (RegularizedConvolution.velocity_eq_mollification (MollifierApproximation.contDiff_mollifier n)
        (MollifierApproximation.hasCompactSupport_mollifier n) (hmem 1 t ht) (hmem ⊤ t ht) x)
  · intro A hA t ht x y hxy
    rw [heq t ht x, heq t ht y]
    exact RegularizedConvolution.sequence_velocity_sub_le_osgood
      (hmem 1 t ht) (hmem ⊤ t ht) (hM t ht) hA n x y hxy
  · intro t ht x
    rw [heq t ht x]
    exact RegularizedConvolution.norm_sequence_velocity_error_le
      (hmem 1 t ht) (hmem ⊤ t ht) (hM t ht) n x

/-- One positive radius and one actual label space are fixed before every
regularization index. No configuration or flow is supplied as a hypothesis. -/
theorem exists_regularized_family {w₀ : Plane → ℝ}
    (hw₁ : MemLp w₀ 1 volume) (hwTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀) :
    ∃ R > 0, (∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) R → w₀ x = 0) ∧
      ∀ n : ℕ, ∃ X : ℝ → C(Labels R, Plane), Conclusion w₀ hw₁ n R X := by
  obtain ⟨R, hR, hsupp⟩ := exists_positive_support_radius hc
  exact ⟨R, hR, hsupp, fun n => exists_on_label_ball hw₁ hwTop hsupp n⟩

/-- Choose an actual sequence on that same label space. The selection does
not change the datum, kernel, flow definitions, or any proved equation. -/
theorem exists_regularized_sequence {w₀ : Plane → ℝ}
    (hw₁ : MemLp w₀ 1 volume) (hwTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀) :
    ∃ R > 0, (∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) R → w₀ x = 0) ∧
      ∃ X : ℕ → ℝ → C(Labels R, Plane), ∀ n : ℕ, Conclusion w₀ hw₁ n R (X n) := by
  obtain ⟨R, hR, hsupp, hfamily⟩ := exists_regularized_family hw₁ hwTop hc
  choose X hX using hfamily
  exact ⟨R, hR, hsupp, X, hX⟩

theorem exists_regularized_transport {w₀ : Plane → ℝ}
    (hw₁ : MemLp w₀ 1 volume) (hwTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀) (n : ℕ) :
    ∃ R > 0, ∃ X : ℝ → C(Labels R, Plane), Conclusion w₀ hw₁ n R X := by
  obtain ⟨R, hR, _, hfamily⟩ := exists_regularized_family hw₁ hwTop hc
  obtain ⟨X, hX⟩ := hfamily n
  exact ⟨R, hR, X, hX⟩

end EulerLean.Euler.RegularizedEuler
