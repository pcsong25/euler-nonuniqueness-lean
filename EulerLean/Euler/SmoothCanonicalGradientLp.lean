import EulerLean.Euler.RegularizedKernel
import EulerLean.Euler.NeutralCanonicalL2
import EulerLean.Euler.ConvectionIntegration
import EulerLean.Euler.CompactLabelTransport
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Genuine L2 membership of the smooth canonical velocity gradient

This dense-core prerequisite uses ONLY an actual smooth compact scalar
source rho. The regularized-kernel convolution supplies the true spatial
Frechet derivative. Each derivative column is the actual canonical
velocity of D rho[e]. Compact-test integration by parts proves genuine
integrability and ZERO total mass of this directional source; its true
compact support and finite L1/L3 norms are also derived.

The proved neutral canonical-velocity theorem then supplies actual global
L2 membership via the near/far split, inverse-square cancellation tail and
genuine exterior inverse-fourth-power integral. Two continuous linear
column maps reconstruct the full real operator, so its actual operator
norm square is integrable. No global L2 membership of K*rho is required
or asserted: nonzero source mass can still give a 1/|x| velocity tail.

This is qualitative smooth-core L2 regularity. It assumes neither a
singular-integral estimate nor desired derivative integrability, and it
provides no uniform Cq estimate. Differentiation occurs on rho inside the
GENUINE convolution, so the physical pi*J*delta_0 gradient contribution
is not dropped. Physical Riesz identification, full CZ theory and source
Lemma6.2's general-q/L3 bounds remain separate obligations.
-/

noncomputable section
namespace EulerLean.Euler.SmoothCanonicalGradientLp
open Set Filter MeasureTheory ContinuousLinearMap RegularizedKernel
open scoped ENNReal Topology

theorem integrable_and_integral_directionalKernel {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (e : Plane) :
    Integrable (directionalKernel ρ e) volume ∧ (∫ y : Plane, directionalKernel ρ e y) = 0 := by
  exact ConvectionIntegration.integral_fderiv_apply_velocity_eq_zero
    (hρ.of_le (by simp)) contDiff_const hc (by intro x; simp)

theorem memLp_two_directionalVelocity {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (e : Plane) :
    MemLp (canonicalVelocity (directionalKernel ρ e)) 2 volume := by
  have hcont := continuous_directionalKernel hρ e
  have hcompact := hasCompactSupport_directionalKernel hc e
  obtain ⟨R, _, hs⟩ := CompactLabelTransport.exists_positive_support_radius hcompact
  apply NeutralCanonicalL2.memLp_two_canonicalVelocity (q := 3) (by norm_num)
    (hcont.memLp_of_hasCompactSupport hcompact)
  · simpa only [ENNReal.ofReal_ofNat] using
      (hcont.memLp_of_hasCompactSupport hcompact : MemLp (directionalKernel ρ e) 3 volume)
  · exact (integrable_and_integral_directionalKernel hρ hc e).2
  · exact Eventually.of_forall hs

theorem memLp_two_gradient_apply {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (e : Plane) :
    MemLp (fun x : Plane => RegularizedKernel.gradient ρ x e) 2 volume := by
  have heq : (fun x : Plane => RegularizedKernel.gradient ρ x e) =
      canonicalVelocity (directionalKernel ρ e) :=
    funext fun x => gradient_apply_eq_canonicalVelocity hρ hc x e
  rw [heq]
  exact memLp_two_directionalVelocity hρ hc e

theorem memLp_two_gradient {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    MemLp (RegularizedKernel.gradient ρ) 2 volume := by
  let Lre : Plane →L[ℝ] (Plane →L[ℝ] Plane) := smulRightL ℝ Plane Plane Complex.reCLM
  let Lim : Plane →L[ℝ] (Plane →L[ℝ] Plane) := smulRightL ℝ Plane Plane Complex.imCLM
  have hre := Lre.comp_memLp' (memLp_two_gradient_apply hρ hc (1 : Plane))
  have him := Lim.comp_memLp' (memLp_two_gradient_apply hρ hc Complex.I)
  have heq : Lre ∘ (fun x : Plane => RegularizedKernel.gradient ρ x 1) +
      Lim ∘ (fun x : Plane => RegularizedKernel.gradient ρ x Complex.I) =
      RegularizedKernel.gradient ρ := by
    funext x
    ext v
    change v.re • RegularizedKernel.gradient ρ x 1 + v.im • RegularizedKernel.gradient ρ x Complex.I =
      RegularizedKernel.gradient ρ x v
    exact (JacobianArea.apply_real_basis (RegularizedKernel.gradient ρ x) v).symm
  rw [← heq]
  exact hre.add him

theorem memLp_two_fderiv_canonicalVelocity {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    MemLp (fderiv ℝ (canonicalVelocity ρ)) 2 volume := by
  have heq : fderiv ℝ (canonicalVelocity ρ) = RegularizedKernel.gradient ρ :=
    funext fun x => (hasFDerivAt_regularized hρ hc x).fderiv
  rw [heq]
  exact memLp_two_gradient hρ hc

theorem integrable_norm_sq_fderiv_canonicalVelocity {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    Integrable (fun x : Plane => ‖fderiv ℝ (canonicalVelocity ρ) x‖ ^ 2) volume := by
  have hm := memLp_two_fderiv_canonicalVelocity hρ hc
  have hi := (integrable_norm_rpow_iff hm.aestronglyMeasurable
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mpr hm
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using hi

end EulerLean.Euler.SmoothCanonicalGradientLp
