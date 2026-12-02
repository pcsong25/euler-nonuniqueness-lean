import EulerLean.Euler.MollifiedNonlinearPairing
import EulerLean.Euler.MollifiedCurl
import EulerLean.Euler.ConvectionIntegration

/-!
# Actual canonical convection against compact stream tests

Bounded continuous velocities converge in the genuinely integrable compact
convective pairing. For the actual spatial mollifications of one canonical
field, this limit and the proved nonlinear vorticity-pairing limit pass the
classical stream-test identity to the rough field. Actual weak divergence
and physical curl of the canonical integral supply every smooth identity.
No spatial derivative of the rough velocity is assumed. This is a fixed-time
identity, not a momentum equation or spacetime integration theorem.
-/

noncomputable section

namespace EulerLean.Euler.CanonicalConvection

open Set Filter MeasureTheory ConvectionIntegration PlanarConvection MollifierApproximation
open scoped Topology ENNReal

def convectiveTest (u φ : Plane → Plane) (x : Plane) : ℝ :=
  inner ℝ (u x) (fderiv ℝ φ x (u x))

theorem continuous_convectiveTest {u φ : Plane → Plane} (hu : Continuous u)
    (hφ : ContDiff ℝ 1 φ) : Continuous (convectiveTest u φ) :=
  hu.inner ((hφ.continuous_fderiv (by simp)).clm_apply hu)

theorem integrable_convectiveTest {u φ : Plane → Plane} (hu : Continuous u)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Integrable (convectiveTest u φ) volume := by
  apply (continuous_convectiveTest hu hφ).integrable_of_hasCompactSupport
  apply (hc.fderiv (𝕜 := ℝ)).mono'
  intro x hx
  apply subset_tsupport (fderiv ℝ φ)
  rw [Function.mem_support] at hx ⊢
  intro hz
  exact hx (by simp only [convectiveTest, hz, zero_apply, inner_zero_right])

theorem norm_convectiveTest_le {u φ : Plane → Plane} {U : ℝ}
    (hspeed : ∀ x, ‖u x‖ ≤ U) (x : Plane) :
    ‖convectiveTest u φ x‖ ≤ ‖fderiv ℝ φ x‖ * U ^ 2 := by
  calc
    _ ≤ ‖u x‖ * ‖fderiv ℝ φ x (u x)‖ := norm_inner_le_norm _ _
    _ ≤ ‖u x‖ * (‖fderiv ℝ φ x‖ * ‖u x‖) :=
      mul_le_mul_of_nonneg_left ((fderiv ℝ φ x).le_opNorm _) (norm_nonneg _)
    _ = ‖fderiv ℝ φ x‖ * ‖u x‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hspeed x) 2) (norm_nonneg _)

/-- Actual bounded velocities require only pointwise convergence here.
The true compact derivative supplies the integrable common majorant. -/
theorem convective_pairing_tendsto {u : Plane → Plane} {v : ℕ → Plane → Plane}
    (_hu : Continuous u) (hv : ∀ n, Continuous (v n))
    {U : ℝ} (hspeed : ∀ n x, ‖v n x‖ ≤ U)
    (hconv : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (u x)))
    {φ : Plane → Plane} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => ∫ x : Plane, convectiveTest (v n) φ x)
      atTop (𝓝 (∫ x : Plane, convectiveTest u φ x)) := by
  have hi : Integrable (fun x => ‖fderiv ℝ φ x‖ * U ^ 2) volume :=
    ((hφ.continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport
      (hc.fderiv (𝕜 := ℝ)).norm).mul_const _
  apply tendsto_integral_of_dominated_convergence _
    (fun n => (continuous_convectiveTest (hv n) hφ).aestronglyMeasurable) hi
    (fun n => Eventually.of_forall fun x => norm_convectiveTest_le (hspeed n) x)
  exact Eventually.of_forall fun x =>
    (hconv x).inner ((fderiv ℝ φ x).continuous.tendsto (u x) |>.comp (hconv x))

/-- The rough canonical field satisfies the actual stream-test convection
identity with the physical factor -2π. All tested integrabilities are proved.
Spatial mollification is of this same fixed field, and every prerequisite
comes from the real L1/L∞ vorticity rather than an assumed rough identity. -/
theorem canonical_convection_stream_test {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x => inner ℝ (canonicalVelocity ω x)
      (fderiv ℝ (streamTest ψ) x (canonicalVelocity ω x))) volume ∧
    Integrable (fun x => ω x * fderiv ℝ ψ x (canonicalVelocity ω x)) volume ∧
    (∫ x : Plane, inner ℝ (canonicalVelocity ω x)
      (fderiv ℝ (streamTest ψ) x (canonicalVelocity ω x))) =
      -(2 * Real.pi) * ∫ x : Plane, ω x * fderiv ℝ ψ x (canonicalVelocity ω x) := by
  let u := canonicalVelocity ω
  let v := fun n => VelocityMollification.velocity (mollifier n) (fun _ : ℝ => u) 0
  let M := (eLpNorm ω 1 volume).toReal + (eLpNorm ω ⊤ volume).toReal
  let U := (2 * Real.pi + 1) * M
  let C := (28 * Real.pi + 8) * M
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hu : Continuous u := continuous_canonicalVelocity_of_memLp_one_top h1 hTop
  have hfield : ContinuousOn (Function.uncurry (fun _ : ℝ => u))
      (Icc (0 : ℝ) 1 ×ˢ univ) := (hu.comp continuous_snd).continuousOn
  have hv (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (v n) :=
    VelocityMollification.contDiff_velocity (v := fun _ : ℝ => u)
      (contDiff_mollifier n) (hasCompactSupport_mollifier n) hfield hz
  have hspeed : ∀ n x, ‖v n x‖ ≤ U := fun n x =>
    MollifierApproximation.norm_velocity_le (v := fun _ : ℝ => u) (a := 0) (b := 1)
      (fun _ _ y => norm_canonicalVelocity_le_uniform_one_top h1 hTop le_rfl y) hz n x
  have hmod : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : Plane, ‖x - y‖ ≤ 1 →
      ‖u x - u y‖ ≤ C * Osgood.osgoodModulus 1 ‖x - y‖ :=
    fun _ _ x y hxy => Osgood.canonicalVelocity_sub_le_osgood h1 hTop le_rfl le_rfl x y hxy
  have hunif : TendstoUniformly v u atTop := by
    have hall := MollifierApproximation.tendstoUniformly_velocity
      (v := fun _ : ℝ => u) (a := 0) (b := 1)
      (fun _ _ => hu.aestronglyMeasurable) (show 0 ≤ C by dsimp [C, M]; positivity) hmod
    exact hall.comp (fun x : Plane => ((⟨0, hz⟩ : Icc (0 : ℝ) 1), x))
  have hcanonical : ∀ᵐ x ∂(volume : Measure Plane),
      Integrable (fun y : Plane => ω y • kernel (x - y)) volume ∧
        u x = ∫ y : Plane, ω y • kernel (x - y) :=
    Eventually.of_forall fun x => ⟨integrable_vorticity_smul_kernel_of_memLp_one_top h1 hTop x, rfl⟩
  have hdiv (n : ℕ) (x : Plane) :
      LinearMap.trace ℝ Plane (fderiv ℝ (v n) x).toLinearMap = 0 := by
    rw [(VelocityMollification.hasFDerivAt_velocity (v := fun _ : ℝ => u)
      (contDiff_mollifier n) (hasCompactSupport_mollifier n) hfield hz x).fderiv]
    exact VelocityMollification.trace_derivative_eq_zero (v := fun _ : ℝ => u)
      (contDiff_mollifier n) (hasCompactSupport_mollifier n) hfield hz
      (fun _ hφ hcφ => canonical_spatial_distributionally_divergenceFree h1 hcanonical hφ hcφ) x
  have hcurl (n : ℕ) (x : Plane) : curlMap (fderiv ℝ (v n) x) =
      2 * Real.pi * ∫ z : Plane, ω z * mollifier n (x - z) := by
    rw [(VelocityMollification.hasFDerivAt_velocity (v := fun _ : ℝ => u)
      (contDiff_mollifier n) (hasCompactSupport_mollifier n) hfield hz x).fderiv]
    exact (MollifiedCurl.curl_derivative_eq_vorticity_integral (v := fun _ : ℝ => u)
      (contDiff_mollifier n) (hasCompactSupport_mollifier n) hfield hz
      (fun _ hφ hcφ => canonical_spatial_distributional_curl h1 hcanonical hφ hcφ) x).2
  have hsmooth (n : ℕ) : (∫ x : Plane, convectiveTest (v n) (streamTest ψ) x) =
      -(2 * Real.pi) * ∫ x : Plane,
        (∫ z : Plane, ω z * mollifier n (x - z)) * fderiv ℝ ψ x (v n x) := by
    have hid := (convection_stream_test ((hv n).of_le (by simp)) hψ hc (hdiv n)).2.2
    change (∫ x : Plane, convectiveTest (v n) (streamTest ψ) x) = _ at hid
    rw [hid]
    simp_rw [hcurl n, mul_assoc]
    simp only [integral_const_mul]
    ring
  have hleft := convective_pairing_tendsto hu (fun n => (hv n).continuous) hspeed
    hunif.tendsto_at ((contDiff_streamTest hψ).of_le (by simp)) (hasCompactSupport_streamTest hc)
  have hright := MollifiedNonlinearPairing.nonlinear_pairing_tendsto h1 hu hv hspeed hunif hψ hc
  refine ⟨integrable_convectiveTest hu ((contDiff_streamTest hψ).of_le (by simp))
    (hasCompactSupport_streamTest hc), hright.2.1, ?_⟩
  have heq : (fun n => ∫ x : Plane, convectiveTest (v n) (streamTest ψ) x) =
      (fun n => -(2 * Real.pi) * ∫ x : Plane,
        (∫ z : Plane, ω z * mollifier n (x - z)) * fderiv ℝ ψ x (v n x)) := funext hsmooth
  rw [heq] at hleft
  exact tendsto_nhds_unique hleft (hright.2.2.const_mul (-(2 * Real.pi)))

/-- Every canonical hypothesis above is supplied by the actual bounded
transport construction, for the same physical-time field and vorticity.
This exports the fixed-time identity for subsequent genuine time integration. -/
theorem constructed_convection_stream_test {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {X : ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x => inner ℝ (BoundedEulerFlow.field w₀ R X t x)
      (fderiv ℝ (streamTest ψ) x (BoundedEulerFlow.field w₀ R X t x))) volume ∧
    Integrable (fun x => BoundedEulerTransport.vorticity w₀ R X t x *
      fderiv ℝ ψ x (BoundedEulerFlow.field w₀ R X t x)) volume ∧
    (∫ x : Plane, inner ℝ (BoundedEulerFlow.field w₀ R X t x)
      (fderiv ℝ (streamTest ψ) x (BoundedEulerFlow.field w₀ R X t x))) =
      -(2 * Real.pi) * ∫ x : Plane, BoundedEulerTransport.vorticity w₀ R X t x *
        fderiv ℝ ψ x (BoundedEulerFlow.field w₀ R X t x) := by
  have heq : canonicalVelocity (BoundedEulerTransport.vorticity w₀ R X t) =
      BoundedEulerFlow.field w₀ R X t :=
    funext fun x => (BoundedEulerTransport.field_eq_canonicalVelocity h1 hTop hsupport hX t ht x).symm
  have hid := canonical_convection_stream_test
    (BoundedEulerTransport.memLp_vorticity h1 hTop hsupport hX 1 t ht)
    (BoundedEulerTransport.memLp_vorticity h1 hTop hsupport hX ⊤ t ht) hψ hc
  simpa only [heq] using hid

end EulerLean.Euler.CanonicalConvection
