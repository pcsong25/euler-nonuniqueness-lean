import EulerLean.Euler.HarmonicLpLiouville
import EulerLean.Euler.SmoothedMomentumDivergence
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Actual weak harmonic L2 rigidity on the whole plane

An actual real L2 function whose tested distributional Laplacian vanishes
is almost everywhere zero. The genuine compact-kernel convolution is smooth,
bounded and L2 by the audited convolution results. Actual directional
convolution derivatives and the translated/reflected scalar test identify
its classical Laplacian with the given weak pairing. The absolute tested
integrabilities are proved before addition, subtraction or integral exchange.

Classical bounded harmonic Liouville, together with the true finite L2 norm,
then makes every such convolution zero. Evaluating against a reflected test
at zero gives all compact smooth test pairings of the ORIGINAL function.
The primary mathlib distributional-test separation theorem proves AE zero
from actual local integrability. No approximate-identity limit or assumed
weak-to-classical regularity is needed.

The equality corollary compares two actual L2 functions with equal tested
Laplacians. This is an analytic uniqueness leaf. An eventual physical Riesz
application must still prove its actual derivative and multiplier candidates
are L2 and satisfy those tested identities; neither claim is assumed here
for a canonical velocity. No global L2 velocity, CZ estimate or pressure
conclusion is supplied.
-/

noncomputable section
namespace EulerLean.Euler.WeakHarmonicL2
open Set Filter MeasureTheory CompactConvolutionLp ConvolutionDirectionalDerivative
open scoped ENNReal Topology Convolution

theorem laplacian_eq_directionalKernels {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : Plane) :
    Laplacian.laplacian ψ x = directionalKernel (directionalKernel ψ 1) 1 x +
      directionalKernel (directionalKernel ψ Complex.I) Complex.I x := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← SmoothedResidualDifferentiation.fderiv_directionalKernel_apply hψ x 1 1,
    ← SmoothedResidualDifferentiation.fderiv_directionalKernel_apply hψ x Complex.I Complex.I]
  rfl

theorem contDiff_laplacian {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (Laplacian.laplacian ψ) := by
  have he := funext (laplacian_eq_directionalKernels hψ)
  rw [he]
  exact (contDiff_directionalKernel (contDiff_directionalKernel hψ 1) 1).add
    (contDiff_directionalKernel (contDiff_directionalKernel hψ Complex.I) Complex.I)

theorem hasCompactSupport_laplacian {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    HasCompactSupport (Laplacian.laplacian ψ) := by
  have he := funext (laplacian_eq_directionalKernels hψ)
  rw [he]
  exact (hasCompactSupport_directionalKernel (hasCompactSupport_directionalKernel hc 1) 1).add
    (hasCompactSupport_directionalKernel (hasCompactSupport_directionalKernel hc Complex.I) Complex.I)

theorem integrable_mul_test_laplacian {f : Plane → ℝ} (hf : MemLp f 2 volume)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x : Plane => f x * Laplacian.laplacian ψ x) volume := by
  have hi := (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    (contDiff_laplacian hψ).continuous (hasCompactSupport_laplacian hψ hc)
  simpa only [smul_eq_mul, mul_comm] using hi

theorem laplacian_convolve_eq_integral {f : Plane → ℝ} (hf : MemLp f 2 volume)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) (x : Plane) :
    Integrable (fun y : Plane => f y * Laplacian.laplacian
      (TensorMomentumTests.reflectedKernel ψ x) y) volume ∧
    Laplacian.laplacian (convolve ψ f) x = ∫ y : Plane,
      f y * Laplacian.laplacian (TensorMomentumTests.reflectedKernel ψ x) y := by
  refine ⟨integrable_mul_test_laplacian hf (TensorMomentumTests.contDiff_reflectedKernel hψ x)
    (TensorMomentumTests.hasCompactSupport_reflectedKernel hc x), ?_⟩
  have hC := contDiff_convolve (by norm_num : (1 : ℝ≥0∞) ≤ 2) hf hψ hc
  have hD (e : Plane) : fderiv ℝ (fderiv ℝ (convolve ψ f)) x e e =
      convolve (directionalKernel (directionalKernel ψ e) e) f x := by
    rw [← SmoothedResidualDifferentiation.fderiv_directionalKernel_apply hC x e e]
    exact fderiv_fderiv_convolve_apply (by norm_num : (1 : ℝ≥0∞) ≤ 2) hf hψ hc x e e
  have hi (e : Plane) : Integrable (fun y : Plane =>
      directionalKernel (directionalKernel ψ e) e (x - y) * f y) volume := by
    simpa only [smul_eq_mul] using SmoothedResidualDifferentiation.integrable_reflected
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hf
      (contDiff_directionalKernel (contDiff_directionalKernel hψ e) e)
      (hasCompactSupport_directionalKernel (hasCompactSupport_directionalKernel hc e) e) x
  calc
    _ = convolve (directionalKernel (directionalKernel ψ 1) 1) f x +
        convolve (directionalKernel (directionalKernel ψ Complex.I) Complex.I) f x := by
      simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
        iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hD, hD]
    _ = ∫ y : Plane, (directionalKernel (directionalKernel ψ 1) 1 (x - y) +
        directionalKernel (directionalKernel ψ Complex.I) Complex.I (x - y)) * f y := by
      simp only [convolve, convolution_eq_swap]
      simp_rw [add_mul]
      exact (integral_add (hi 1) (hi Complex.I)).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        dsimp only
        rw [SmoothedMomentumDivergence.laplacian_reflectedKernel hψ,
          laplacian_eq_directionalKernels hψ]
        ring

theorem convolve_eq_zero {f : Plane → ℝ} (hf : MemLp f 2 volume)
    (hw : ∀ φ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x : Plane, f x * Laplacian.laplacian φ x) = 0)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    convolve ψ f = 0 := by
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) volume := by simpa only [ENNReal.ofReal_ofNat] using hf
  have hsm := smooth_bounded_Lp (by norm_num : (1 : ℝ) ≤ 2) hf' hψ hc
  apply HarmonicLpLiouville.eq_zero_of_contDiff_laplacian_eq_zero_lp_sum
    (hsm.2.1.of_le (WithTop.coe_le_coe.mpr le_top))
    (fun x => (laplacian_convolve_eq_integral hf hψ hc x).2.trans
      (hw _ (TensorMomentumTests.contDiff_reflectedKernel hψ x)
        (TensorMomentumTests.hasCompactSupport_reflectedKernel hc x))) hsm.2.2.2.2
    (p := 2) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (f := convolve ψ f) (g := 0)
    (by simpa only [ENNReal.ofReal_ofNat] using hsm.2.2.1) MemLp.zero
    (Eventually.of_forall fun _ => by simp)

theorem ae_eq_zero {f : Plane → ℝ} (hf : MemLp f 2 volume)
    (hw : ∀ φ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x : Plane, f x * Laplacian.laplacian φ x) = 0) :
    f =ᵐ[volume] 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.locallyIntegrable (by norm_num))
  intro χ hχ hc
  let ψ : Plane → ℝ := fun y => χ (-y)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hχ.comp contDiff_neg
  have hcψ : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.neg Plane)
  have hz := congrFun (convolve_eq_zero hf hw hψ hcψ) (0 : Plane)
  simp only [convolve, convolution_eq_swap, ψ, zero_sub, neg_neg, Pi.zero_apply] at hz
  exact hz

theorem ae_eq_of_tested_laplacians_eq {f g : Plane → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hw : ∀ φ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x : Plane, f x * Laplacian.laplacian φ x) =
        ∫ x : Plane, g x * Laplacian.laplacian φ x) :
    f =ᵐ[volume] g := by
  have hz := ae_eq_zero (hf.sub hg) (fun φ hφ hc => by
    simp_rw [Pi.sub_apply, sub_mul]
    rw [integral_sub (integrable_mul_test_laplacian hf hφ hc)
      (integrable_mul_test_laplacian hg hφ hc), hw φ hφ hc, sub_self])
  exact hz.mono fun x hx => sub_eq_zero.mp hx

end EulerLean.Euler.WeakHarmonicL2
