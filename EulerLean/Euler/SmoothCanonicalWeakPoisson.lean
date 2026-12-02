import EulerLean.Euler.SmoothCanonicalDivCurl
import EulerLean.Euler.WeakHarmonicL2

/-!
# Genuine weak Poisson identities of the smooth physical canonical field

Both the source rho and the real scalar test psi are actual smooth compact
functions. Real-basis algebra and true Hessian symmetry express each velocity
component times Delta psi through the divergence test of one directional
psi derivative and the curl test of the other. The origin-including canonical
divergence/curl theorems prove all tested integrabilities and the identities
with physical factors +2*pi and -2*pi. There is no global L2 velocity premise.

The actual compact-support convolution derivative identifies D(K*rho)[e]
with K*(D rho[e]), at every point. Applying the same weak velocity identities
to this genuine smooth compact directional source and performing compact-test
integration by parts gives the actual gradient rows:

* Re(Du[e]) tested against Delta psi equals -2*pi times rho D2psi[e,i].
* Im(Du[e]) tested against Delta psi equals +2*pi times rho D2psi[e,1].

All the displayed products have genuine absolute integrability before their
integrals are added or used in integration by parts. No desired weak Poisson
identity, Riesz identification, principal value, derivative norm bound or
pressure law is an input. The full origin contribution remains present; this
is the smooth physical prerequisite for a later L2 multiplier identification,
not a general-q Calderon-Zygmund estimate.
-/

noncomputable section
namespace EulerLean.Euler.SmoothCanonicalWeakPoisson
open Set Filter MeasureTheory ConvolutionDirectionalDerivative
open scoped ENNReal Topology

theorem fderiv_directionalKernel_apply {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x v w : Plane) :
    fderiv ℝ (directionalKernel ψ v) x w = fderiv ℝ (fderiv ℝ ψ) x w v :=
  SmoothedResidualDifferentiation.fderiv_directionalKernel_apply hψ x v w

theorem re_laplacian_density {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (x v : Plane) :
    v.re * Laplacian.laplacian ψ x =
      fderiv ℝ (directionalKernel ψ 1) x v +
        fderiv ℝ (directionalKernel ψ Complex.I) x (perp v) := by
  have hs := (hψ.contDiffAt (x := x)).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
    (1 : Plane) Complex.I
  rw [ConvectionIntegration.fderiv_apply_coordinates (directionalKernel ψ 1),
    ConvectionIntegration.fderiv_apply_coordinates (directionalKernel ψ Complex.I)]
  simp only [fderiv_directionalKernel_apply hψ,
    perp_re, perp_im, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hs]
  ring

theorem im_laplacian_density {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (x v : Plane) :
    v.im * Laplacian.laplacian ψ x =
      fderiv ℝ (directionalKernel ψ Complex.I) x v -
        fderiv ℝ (directionalKernel ψ 1) x (perp v) := by
  have hs := (hψ.contDiffAt (x := x)).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
    (1 : Plane) Complex.I
  rw [ConvectionIntegration.fderiv_apply_coordinates (directionalKernel ψ Complex.I),
    ConvectionIntegration.fderiv_apply_coordinates (directionalKernel ψ 1)]
  simp only [fderiv_directionalKernel_apply hψ,
    perp_re, perp_im, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hs]
  ring

theorem canonical_data {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) :
    ∀ᵐ x ∂(volume : Measure Plane),
      Integrable (fun y : Plane => ρ y • kernel (x - y)) volume ∧
        canonicalVelocity ρ x = ∫ y : Plane, ρ y • kernel (x - y) :=
  Eventually.of_forall fun x => ⟨RegularizedKernel.integrable_integrand hρ hc x, rfl⟩

theorem re_velocity_test {ρ ψ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hcρ : HasCompactSupport ρ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun x : Plane => (canonicalVelocity ρ x).re * Laplacian.laplacian ψ x) volume ∧
      Integrable (fun x : Plane => ρ x * fderiv ℝ ψ x Complex.I) volume ∧
      (∫ x : Plane, (canonicalVelocity ρ x).re * Laplacian.laplacian ψ x) =
        (2 * Real.pi) * ∫ x : Plane, ρ x * fderiv ℝ ψ x Complex.I := by
  have h1 : MemLp ρ 1 volume := hρ.continuous.memLp_of_hasCompactSupport hcρ
  have hd := canonical_spatial_distributionally_divergenceFree h1 (canonical_data hρ hcρ)
    (contDiff_directionalKernel hψ 1) (hasCompactSupport_directionalKernel hcψ 1)
  have hk := canonical_spatial_distributional_curl h1 (canonical_data hρ hcρ)
    (contDiff_directionalKernel hψ Complex.I) (hasCompactSupport_directionalKernel hcψ Complex.I)
  have he : (fun x : Plane => (canonicalVelocity ρ x).re * Laplacian.laplacian ψ x) =
      fun x => fderiv ℝ (directionalKernel ψ 1) x (canonicalVelocity ρ x) +
        fderiv ℝ (directionalKernel ψ Complex.I) x (perp (canonicalVelocity ρ x)) :=
    funext fun x => re_laplacian_density hψ x _
  refine ⟨(hd.1.add hk.1).congr (Eventually.of_forall fun x => (congrFun he x).symm), hk.2.1, ?_⟩
  rw [he, integral_add hd.1 hk.1, hd.2, hk.2.2, zero_add]
  rfl

theorem im_velocity_test {ρ ψ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hcρ : HasCompactSupport ρ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun x : Plane => (canonicalVelocity ρ x).im * Laplacian.laplacian ψ x) volume ∧
      Integrable (fun x : Plane => ρ x * fderiv ℝ ψ x 1) volume ∧
      (∫ x : Plane, (canonicalVelocity ρ x).im * Laplacian.laplacian ψ x) =
        -(2 * Real.pi) * ∫ x : Plane, ρ x * fderiv ℝ ψ x 1 := by
  have h1 : MemLp ρ 1 volume := hρ.continuous.memLp_of_hasCompactSupport hcρ
  have hd := canonical_spatial_distributionally_divergenceFree h1 (canonical_data hρ hcρ)
    (contDiff_directionalKernel hψ Complex.I) (hasCompactSupport_directionalKernel hcψ Complex.I)
  have hk := canonical_spatial_distributional_curl h1 (canonical_data hρ hcρ)
    (contDiff_directionalKernel hψ 1) (hasCompactSupport_directionalKernel hcψ 1)
  have he : (fun x : Plane => (canonicalVelocity ρ x).im * Laplacian.laplacian ψ x) =
      fun x => fderiv ℝ (directionalKernel ψ Complex.I) x (canonicalVelocity ρ x) -
        fderiv ℝ (directionalKernel ψ 1) x (perp (canonicalVelocity ρ x)) :=
    funext fun x => im_laplacian_density hψ x _
  refine ⟨(hd.1.sub hk.1).congr (Eventually.of_forall fun x => (congrFun he x).symm), hk.2.1, ?_⟩
  rw [he, integral_sub hd.1 hk.1, hd.2, hk.2.2]
  simp only [directionalKernel]
  ring

theorem column_eq_canonical_directionalKernel {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (e : Plane) :
    (fun x : Plane => fderiv ℝ (canonicalVelocity ρ) x e) =
      canonicalVelocity (directionalKernel ρ e) := by
  funext x
  have hD : fderiv ℝ (canonicalVelocity ρ) x = RegularizedKernel.gradient ρ x :=
    (RegularizedKernel.hasFDerivAt_regularized hρ hc x).fderiv
  rw [hD]
  exact RegularizedKernel.gradient_apply_eq_canonicalVelocity hρ hc x e

theorem re_gradient_test {ρ ψ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hcρ : HasCompactSupport ρ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ) (e : Plane) :
    Integrable (fun x : Plane => (fderiv ℝ (canonicalVelocity ρ) x e).re *
      Laplacian.laplacian ψ x) volume ∧
      Integrable (fun x : Plane => ρ x * fderiv ℝ (fderiv ℝ ψ) x e Complex.I) volume ∧
      (∫ x : Plane, (fderiv ℝ (canonicalVelocity ρ) x e).re * Laplacian.laplacian ψ x) =
        -(2 * Real.pi) * ∫ x : Plane, ρ x * fderiv ℝ (fderiv ℝ ψ) x e Complex.I := by
  have he := congrFun (column_eq_canonical_directionalKernel hρ hcρ e)
  have hv := re_velocity_test (contDiff_directionalKernel hρ e)
    (hasCompactSupport_directionalKernel hcρ e) hψ hcψ
  have hi : Integrable (fun x : Plane => ρ x * fderiv ℝ (fderiv ℝ ψ) x e Complex.I) volume := by
    have hC := ((contDiff_directionalKernel hψ Complex.I).continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := e))
    have hi := ConvectionIntegration.integrable_mul_compact_right hρ.continuous hC
      ((hasCompactSupport_directionalKernel hcψ Complex.I).fderiv_apply ℝ e)
    simpa only [fderiv_directionalKernel_apply hψ] using hi
  refine ⟨hv.1.congr (Eventually.of_forall fun x => by dsimp only; rw [he]), hi, ?_⟩
  calc
    _ = (2 * Real.pi) * ∫ x : Plane, fderiv ℝ ρ x e * fderiv ℝ ψ x Complex.I := by
      simpa only [he, directionalKernel] using hv.2.2
    _ = -(2 * Real.pi) * ∫ x : Plane, ρ x * fderiv ℝ (fderiv ℝ ψ) x e Complex.I := by
      have hibp := ConvectionIntegration.integral_fderiv_mul_compact
        (hρ.of_le (by simp)) ((contDiff_directionalKernel hψ Complex.I).of_le (by simp))
        (hasCompactSupport_directionalKernel hcψ Complex.I) e
      simp only [fderiv_directionalKernel_apply hψ,
        directionalKernel] at hibp
      rw [hibp]
      ring

theorem im_gradient_test {ρ ψ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hcρ : HasCompactSupport ρ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ) (e : Plane) :
    Integrable (fun x : Plane => (fderiv ℝ (canonicalVelocity ρ) x e).im *
      Laplacian.laplacian ψ x) volume ∧
      Integrable (fun x : Plane => ρ x * fderiv ℝ (fderiv ℝ ψ) x e 1) volume ∧
      (∫ x : Plane, (fderiv ℝ (canonicalVelocity ρ) x e).im * Laplacian.laplacian ψ x) =
        (2 * Real.pi) * ∫ x : Plane, ρ x * fderiv ℝ (fderiv ℝ ψ) x e 1 := by
  have he := congrFun (column_eq_canonical_directionalKernel hρ hcρ e)
  have hv := im_velocity_test (contDiff_directionalKernel hρ e)
    (hasCompactSupport_directionalKernel hcρ e) hψ hcψ
  have hi : Integrable (fun x : Plane => ρ x * fderiv ℝ (fderiv ℝ ψ) x e 1) volume := by
    have hC := ((contDiff_directionalKernel hψ 1).continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := e))
    have hi := ConvectionIntegration.integrable_mul_compact_right hρ.continuous hC
      ((hasCompactSupport_directionalKernel hcψ 1).fderiv_apply ℝ e)
    simpa only [fderiv_directionalKernel_apply hψ] using hi
  refine ⟨hv.1.congr (Eventually.of_forall fun x => by dsimp only; rw [he]), hi, ?_⟩
  calc
    _ = -(2 * Real.pi) * ∫ x : Plane, fderiv ℝ ρ x e * fderiv ℝ ψ x 1 := by
      simpa only [he, directionalKernel] using hv.2.2
    _ = (2 * Real.pi) * ∫ x : Plane, ρ x * fderiv ℝ (fderiv ℝ ψ) x e 1 := by
      have hibp := ConvectionIntegration.integral_fderiv_mul_compact
        (hρ.of_le (by simp)) ((contDiff_directionalKernel hψ 1).of_le (by simp))
        (hasCompactSupport_directionalKernel hcψ 1) e
      simp only [fderiv_directionalKernel_apply hψ,
        directionalKernel] at hibp
      rw [hibp]
      ring

end EulerLean.Euler.SmoothCanonicalWeakPoisson
