import EulerLean.Euler.PlanarConvection
import EulerLean.Euler.JacobianArea
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Compact-test convection integration

Only the test factors have compact support. All products used in integration
by parts are continuous and compactly supported before their integrals are
used. In particular no global integrability or compact support of the kinetic
energy is assumed. The calculus hypotheses are genuine real C1 regularity
for the velocity and real smoothness for the scalar stream test.
-/

noncomputable section

namespace EulerLean.Euler.ConvectionIntegration

open Set MeasureTheory PlanarConvection

theorem integrable_mul_compact_right {f g : Plane → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => f x * g x) volume :=
  (hf.mul hg).integrable_of_hasCompactSupport hc.mul_left

/-- Scalar integration by parts with all three integrability conditions
derived from the compact test, not supplied as assumptions. -/
theorem integral_fderiv_mul_compact {f g : Plane → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (v : Plane) :
    (∫ x : Plane, fderiv ℝ f x v * g x) =
      -(∫ x : Plane, f x * fderiv ℝ g x v) := by
  have hdf := (hf.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have hdg := (hg.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have hi₁ := integrable_mul_compact_right hdf hg.continuous hc
  have hi₂ := integrable_mul_compact_right hf.continuous hdg (hc.fderiv_apply ℝ v)
  have hi₀ := integrable_mul_compact_right hf.continuous hg.continuous hc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁ hi₂ hi₀
    (fun x _ => (hf.differentiable (by simp)) x)
    (fun x _ => (hg.differentiable (by simp)) x)
  linarith

/-- The actual scalar derivative in an arbitrary vector splits in the
physical orthonormal basis 1,i. -/
theorem fderiv_apply_coordinates (f : Plane → ℝ) (x z : Plane) :
    fderiv ℝ f x z = z.re * fderiv ℝ f x 1 + z.im * fderiv ℝ f x Complex.I := by
  have hz : z = z.re • (1 : Plane) + z.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  conv_lhs => rw [hz]
  simp only [map_add, map_smul, smul_eq_mul]

/-- The tested derivative is genuinely integrable because its vector
factor is a compact test, even if the scalar factor grows at infinity. -/
theorem integrable_fderiv_apply_compact {f : Plane → ℝ} {g : Plane → Plane}
    (hf : ContDiff ℝ 1 f) (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => fderiv ℝ f x (g x)) volume := by
  have hcont := (hf.continuous_fderiv (by simp)).clm_apply hg
  apply hcont.integrable_of_hasCompactSupport
  exact hc.mono' (by
    intro x hx
    apply subset_tsupport g
    rw [Function.mem_support] at hx ⊢
    intro hzero
    exact hx (by rw [hzero, map_zero]))

/-- Whole-plane divergence integration by parts for a genuine compact
vector test and an arbitrary C1 scalar. -/
theorem integral_fderiv_apply_compact {f : Plane → ℝ} {g : Plane → Plane}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    (∫ x : Plane, fderiv ℝ f x (g x)) =
      -(∫ x : Plane, f x * LinearMap.trace ℝ Plane (fderiv ℝ g x).toLinearMap) := by
  have hre : ContDiff ℝ 1 (fun x => (g x).re) := Complex.reCLM.contDiff.comp hg
  have him : ContDiff ℝ 1 (fun x => (g x).im) := Complex.imCLM.contDiff.comp hg
  have hcre : HasCompactSupport (fun x => (g x).re) := hc.comp_left (by simp)
  have hcim : HasCompactSupport (fun x => (g x).im) := hc.comp_left (by simp)
  have hdre (x : Plane) : fderiv ℝ (fun y => (g y).re) x = Complex.reCLM.comp (fderiv ℝ g x) :=
    (Complex.reCLM.hasFDerivAt.comp x ((hg.differentiable (by simp)) x).hasFDerivAt).fderiv
  have hdim (x : Plane) : fderiv ℝ (fun y => (g y).im) x = Complex.imCLM.comp (fderiv ℝ g x) :=
    (Complex.imCLM.hasFDerivAt.comp x ((hg.differentiable (by simp)) x).hasFDerivAt).fderiv
  have h₁ := integral_fderiv_mul_compact hf hre hcre (1 : Plane)
  have h₂ := integral_fderiv_mul_compact hf him hcim Complex.I
  have hdf := hf.continuous_fderiv (by simp)
  have hi₁ := integrable_mul_compact_right (hdf.clm_apply (continuous_const (y := (1 : Plane)))) hre.continuous hcre
  have hi₂ := integrable_mul_compact_right (hdf.clm_apply (continuous_const (y := Complex.I))) him.continuous hcim
  have hj₁ := integrable_mul_compact_right hf.continuous
    ((hre.continuous_fderiv (by simp)).clm_apply (continuous_const (y := (1 : Plane)))) (hcre.fderiv_apply ℝ 1)
  have hj₂ := integrable_mul_compact_right hf.continuous
    ((him.continuous_fderiv (by simp)).clm_apply (continuous_const (y := Complex.I))) (hcim.fderiv_apply ℝ Complex.I)
  calc
    (∫ x : Plane, fderiv ℝ f x (g x)) =
        (∫ x : Plane, fderiv ℝ f x 1 * (g x).re) +
          (∫ x : Plane, fderiv ℝ f x Complex.I * (g x).im) := by
      rw [← integral_add hi₁ hi₂]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [fderiv_apply_coordinates, mul_comm (g x).re, mul_comm (g x).im]
    _ = -(∫ x : Plane, f x * fderiv ℝ (fun y => (g y).re) x 1) -
          (∫ x : Plane, f x * fderiv ℝ (fun y => (g y).im) x Complex.I) := by rw [h₁, h₂]; ring
    _ = -(∫ x : Plane, f x * LinearMap.trace ℝ Plane (fderiv ℝ g x).toLinearMap) := by
      rw [sub_eq_add_neg, ← neg_add, ← integral_add hj₁ hj₂]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [JacobianArea.trace_coordinates, hdre, hdim, ContinuousLinearMap.comp_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, mul_add]

def streamTest (ψ : Plane → ℝ) (x : Plane) : Plane := perp (gradient ψ x)

theorem contDiff_streamTest {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (streamTest ψ) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ψ) := contDiff_infty_iff_fderiv.mp hψ |>.2
  exact (ContinuousLinearMap.mul ℝ Plane Complex.I).contDiff.comp
    ((InnerProductSpace.toDual ℝ Plane).symm.contDiff.comp hd)

theorem hasCompactSupport_streamTest {ψ : Plane → ℝ} (hc : HasCompactSupport ψ) :
    HasCompactSupport (streamTest ψ) := by
  exact (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L => perp ((InnerProductSpace.toDual ℝ Plane).symm L)) (by simp [perp])

theorem gradient_re (ψ : Plane → ℝ) (x : Plane) :
    (gradient ψ x).re = fderiv ℝ ψ x 1 := by
  have h := congrArg (fun L : Plane →L[ℝ] ℝ => L 1) (toDual_gradient (f := ψ) (x := x))
  change ((1 : ℂ) * star (gradient ψ x)).re = _ at h
  simpa only [one_mul, Complex.star_def, Complex.conj_re] using h

theorem gradient_im (ψ : Plane → ℝ) (x : Plane) :
    (gradient ψ x).im = fderiv ℝ ψ x Complex.I := by
  have h := congrArg (fun L : Plane →L[ℝ] ℝ => L Complex.I) (toDual_gradient (f := ψ) (x := x))
  change (Complex.I * star (gradient ψ x)).re = _ at h
  simpa only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    Complex.star_def, Complex.conj_im, zero_sub, neg_neg] using h

theorem trace_fderiv_streamTest {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : Plane) :
    LinearMap.trace ℝ Plane (fderiv ℝ (streamTest ψ) x).toLinearMap = 0 := by
  have hdf : Differentiable ℝ (fderiv ℝ ψ) :=
    (contDiff_infty_iff_fderiv.mp hψ).2.differentiable (by simp)
  have hsym := (hψ.contDiffAt (x := x)).isSymmSndFDerivAt (by
    rw [show minSmoothness ℝ 2 = 2 by norm_num]
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) (1 : Plane) Complex.I
  have heq : streamTest ψ = fun y =>
      -(fderiv ℝ ψ y Complex.I) • (1 : Plane) + (fderiv ℝ ψ y 1) • Complex.I := by
    funext y
    apply Complex.ext <;> simp [streamTest, gradient_re, gradient_im, Complex.real_smul]
  have h₁ := (ContinuousLinearMap.apply ℝ ℝ Complex.I).hasFDerivAt.comp x (hdf x).hasFDerivAt
  have h₂ := (ContinuousLinearMap.apply ℝ ℝ (1 : Plane)).hasFDerivAt.comp x (hdf x).hasFDerivAt
  have hd := (h₁.neg.smul_const (1 : Plane)).add (h₂.smul_const Complex.I)
  have hd' : HasFDerivAt (streamTest ψ)
      ((-(ContinuousLinearMap.apply ℝ ℝ Complex.I).comp (fderiv ℝ (fderiv ℝ ψ) x)).smulRight (1 : Plane) +
        ((ContinuousLinearMap.apply ℝ ℝ (1 : Plane)).comp (fderiv ℝ (fderiv ℝ ψ) x)).smulRight Complex.I) x := by
    convert! hd using 1
  rw [hd'.fderiv, JacobianArea.trace_coordinates]
  simp [ContinuousLinearMap.comp_apply, Complex.real_smul]
  linarith [hsym]

/-- Kinetic-energy cancellation does not require E to be integrable or
compactly supported: only the differentiated smooth scalar test is compact. -/
theorem integral_fderiv_streamTest_eq_zero {E ψ : Plane → ℝ}
    (hE : ContDiff ℝ 1 E) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x => fderiv ℝ E x (streamTest ψ x)) volume ∧
      (∫ x : Plane, fderiv ℝ E x (streamTest ψ x)) = 0 := by
  have hct := hasCompactSupport_streamTest hc
  have ht := contDiff_streamTest hψ
  refine ⟨integrable_fderiv_apply_compact hE ht.continuous hct, ?_⟩
  rw [integral_fderiv_apply_compact hE (ht.of_le (by simp)) hct]
  simp [trace_fderiv_streamTest hψ]

/-- No boundary integral remains for a genuine C1 compact vector field. -/
theorem integral_trace_fderiv_compact {g : Plane → Plane}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    (∫ x : Plane, LinearMap.trace ℝ Plane (fderiv ℝ g x).toLinearMap) = 0 := by
  have h := integral_fderiv_apply_compact (f := fun _ => (1 : ℝ)) contDiff_const hg hc
  simpa using h.symm

/-- Actual product differentiation, including the trace of the rank-one
term, in the physical real plane. -/
theorem trace_fderiv_smul {f : Plane → ℝ} {u : Plane → Plane} {x : Plane}
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) :
    LinearMap.trace ℝ Plane (fderiv ℝ (f • u) x).toLinearMap =
      fderiv ℝ f x (u x) + f x * LinearMap.trace ℝ Plane (fderiv ℝ u x).toLinearMap := by
  rw [(hf.hasFDerivAt.smul hu.hasFDerivAt).fderiv, JacobianArea.trace_coordinates,
    JacobianArea.trace_coordinates, fderiv_apply_coordinates f]
  simp [ContinuousLinearMap.smulRight_apply, Complex.real_smul]
  ring

/-- Compact scalar transport against an arbitrary C1 divergence-free
velocity has zero integral; global velocity integrability is unnecessary. -/
theorem integral_fderiv_apply_velocity_eq_zero {f : Plane → ℝ} {u : Plane → Plane}
    (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport f)
    (hdiv : ∀ x, LinearMap.trace ℝ Plane (fderiv ℝ u x).toLinearMap = 0) :
    Integrable (fun x => fderiv ℝ f x (u x)) volume ∧
      (∫ x : Plane, fderiv ℝ f x (u x)) = 0 := by
  have hcont : Continuous (fun x => fderiv ℝ f x (u x)) :=
    (hf.continuous_fderiv (by simp)).clm_apply hu.continuous
  have hcompact : HasCompactSupport (fun x => fderiv ℝ f x (u x)) := by
    apply (hc.fderiv (𝕜 := ℝ)).mono'
    intro x hx
    apply subset_tsupport (fderiv ℝ f)
    rw [Function.mem_support] at hx ⊢
    intro hz
    exact hx (by rw [hz]; rfl)
  refine ⟨hcont.integrable_of_hasCompactSupport hcompact, ?_⟩
  have h := integral_trace_fderiv_compact (hf.smul hu) hc.smul_right
  simpa only [trace_fderiv_smul ((hf.differentiable (by simp)) _) ((hu.differentiable (by simp)) _),
    hdiv, mul_zero, add_zero] using h

theorem integrable_inner_compact_right {f g : Plane → Plane}
    (hf : Continuous f) (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => inner ℝ (f x) (g x)) volume := by
  apply (hf.inner hg).integrable_of_hasCompactSupport
  apply hc.mono'
  intro x hx
  apply subset_tsupport g
  rw [Function.mem_support] at hx ⊢
  intro hz
  exact hx (by rw [hz, inner_zero_right])

/-- The actual convection integration by parts for an arbitrary compact
C1 vector test. Both nonlinear products are proved integrable. -/
theorem convection_integration_by_parts {u g : Plane → Plane}
    (hu : ContDiff ℝ 1 u) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (hdiv : ∀ x, LinearMap.trace ℝ Plane (fderiv ℝ u x).toLinearMap = 0) :
    Integrable (fun x => inner ℝ (fderiv ℝ u x (u x)) (g x)) volume ∧
      Integrable (fun x => inner ℝ (u x) (fderiv ℝ g x (u x))) volume ∧
      (∫ x : Plane, inner ℝ (u x) (fderiv ℝ g x (u x))) =
        -(∫ x : Plane, inner ℝ (fderiv ℝ u x (u x)) (g x)) := by
  have hdu := (hu.continuous_fderiv (by simp)).clm_apply hu.continuous
  have hdg := (hg.continuous_fderiv (by simp)).clm_apply hu.continuous
  have hcg : HasCompactSupport (fun x => fderiv ℝ g x (u x)) := by
    apply (hc.fderiv (𝕜 := ℝ)).mono'
    intro x hx
    apply subset_tsupport (fderiv ℝ g)
    rw [Function.mem_support] at hx ⊢
    intro hz
    exact hx (by rw [hz]; rfl)
  have hi₁ := integrable_inner_compact_right hdu hg.continuous hc
  have hi₂ := integrable_inner_compact_right hu.continuous hdg hcg
  have hinner : ContDiff ℝ 1 (fun x => inner ℝ (u x) (g x)) := hu.inner ℝ hg
  have hcinner : HasCompactSupport (fun x => inner ℝ (u x) (g x)) := by
    apply hc.mono'
    intro x hx
    apply subset_tsupport g
    rw [Function.mem_support] at hx ⊢
    intro hz
    exact hx (by rw [hz, inner_zero_right])
  have hd (x : Plane) : fderiv ℝ (fun y => inner ℝ (u y) (g y)) x (u x) =
      inner ℝ (fderiv ℝ u x (u x)) (g x) + inner ℝ (u x) (fderiv ℝ g x (u x)) := by
    rw [(((hu.differentiable (by simp)) x).hasFDerivAt.inner ℝ
      (((hg.differentiable (by simp)) x).hasFDerivAt)).fderiv]
    simp [real_inner_comm]
    ring
  have h := (integral_fderiv_apply_velocity_eq_zero hinner hu hcinner hdiv).2
  simp_rw [hd] at h
  rw [integral_add hi₁ hi₂] at h
  exact ⟨hi₁, hi₂, by linarith⟩

/-- The exact classical compact stream-test convection identity. It uses
physical curl and the counterclockwise perpendicular map, so its sign is
negative. Every integral is certified integrable before the equality. -/
theorem convection_stream_test {u : Plane → Plane} {ψ : Plane → ℝ}
    (hu : ContDiff ℝ 1 u) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hdiv : ∀ x, LinearMap.trace ℝ Plane (fderiv ℝ u x).toLinearMap = 0) :
    Integrable (fun x => inner ℝ (u x) (fderiv ℝ (streamTest ψ) x (u x))) volume ∧
      Integrable (fun x => curlMap (fderiv ℝ u x) * fderiv ℝ ψ x (u x)) volume ∧
      (∫ x : Plane, inner ℝ (u x) (fderiv ℝ (streamTest ψ) x (u x))) =
        -(∫ x : Plane, curlMap (fderiv ℝ u x) * fderiv ℝ ψ x (u x)) := by
  have ht := contDiff_streamTest hψ
  have hct := hasCompactSupport_streamTest hc
  have hE : ContDiff ℝ 1 (kineticEnergy u) := (hu.norm_sq ℝ).div_const 2
  have hKE := integral_fderiv_streamTest_eq_zero hE hψ hc
  have hIBP := convection_integration_by_parts hu (ht.of_le (by simp)) hct hdiv
  have hpoint (x : Plane) : inner ℝ (fderiv ℝ u x (u x)) (streamTest ψ x) =
      fderiv ℝ (kineticEnergy u) x (streamTest ψ x) + curlMap (fderiv ℝ u x) * fderiv ℝ ψ x (u x) :=
    lamb_identity_stream_test (((hu.differentiable (by simp)) x).hasFDerivAt)
      (((hψ.differentiable (by simp)) x))
  have hi : Integrable (fun x => curlMap (fderiv ℝ u x) * fderiv ℝ ψ x (u x)) volume := by
    apply (hIBP.1.sub hKE.1).congr
    filter_upwards [] with x
    simp only [Pi.sub_apply]
    rw [hpoint]
    ring
  refine ⟨hIBP.2.1, hi, ?_⟩
  rw [hIBP.2.2]
  congr 1
  simp_rw [hpoint]
  rw [integral_add hKE.1 hi, hKE.2, zero_add]

end EulerLean.Euler.ConvectionIntegration
