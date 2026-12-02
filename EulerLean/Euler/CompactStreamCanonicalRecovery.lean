import EulerLean.Euler.CanonicalCurl
import EulerLean.Euler.ConvectionIntegration
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Recovering an actual compact stream field from its normalized curl

For a genuine smooth compact scalar P, the physical curl of J grad P
is Delta P, so its manuscript vorticity is Delta P/(2*pi). The actual
translated kernel curl and divergence identities, tested against the two
first derivatives of P, recover the field directly. Every tested singular
integral is absolutely integrable before the four identities are combined.
No harmonic uniqueness, assigned vorticity, or flow existence is assumed.
Only fixed spatial time is addressed here; spacetime-path regularity and
the construction of a localized regular Lagrangian flow are separate.
-/

noncomputable section
namespace EulerLean.Euler.CompactStreamCanonicalRecovery

open Set Filter MeasureTheory
open scoped ENNReal Topology

def directional (P : Plane → ℝ) (v : Plane) (x : Plane) : ℝ := fderiv ℝ P x v

def vorticity (P : Plane → ℝ) (x : Plane) : ℝ := Laplacian.laplacian P x / (2 * Real.pi)

theorem contDiff_directional {P : Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) (v : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (directional P v) :=
  ((contDiff_infty_iff_fderiv.mp hP).2).clm_apply contDiff_const

theorem hasCompactSupport_directional {P : Plane → ℝ} (hc : HasCompactSupport P) (v : Plane) :
    HasCompactSupport (directional P v) := hc.fderiv_apply ℝ v

theorem fderiv_directional {P : Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) (v x : Plane) :
    fderiv ℝ (directional P v) x =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ P) x) := by
  exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
    ((((contDiff_infty_iff_fderiv.mp hP).2).differentiable (by simp)) x).hasFDerivAt).fderiv

theorem laplacian_coordinates (P : Plane → ℝ) (x : Plane) :
    Laplacian.laplacian P x =
      fderiv ℝ (fderiv ℝ P) x 1 1 + fderiv ℝ (fderiv ℝ P) x Complex.I Complex.I := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem contDiff_laplacian {P : Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) :
    ContDiff ℝ (⊤ : ℕ∞) (Laplacian.laplacian P) := by
  have hd := (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hP).2).2
  have hv (v : Plane) : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ (fderiv ℝ P) x v v) :=
    (hd.clm_apply contDiff_const).clm_apply contDiff_const
  rw [show Laplacian.laplacian P = fun x =>
    fderiv ℝ (fderiv ℝ P) x 1 1 + fderiv ℝ (fderiv ℝ P) x Complex.I Complex.I from
      funext (laplacian_coordinates P)]
  exact (hv 1).add (hv Complex.I)

theorem hasCompactSupport_laplacian {P : Plane → ℝ} (hc : HasCompactSupport P) :
    HasCompactSupport (Laplacian.laplacian P) := by
  have hh := ((hc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).comp_left
    (g := fun B : Plane →L[ℝ] Plane →L[ℝ] ℝ => B 1 1 + B Complex.I Complex.I) (by simp)
  convert! hh using 1
  funext x
  exact laplacian_coordinates P x

theorem contDiff_vorticity {P : Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) :
    ContDiff ℝ (⊤ : ℕ∞) (vorticity P) := (contDiff_laplacian hP).div_const (2 * Real.pi)

theorem hasCompactSupport_vorticity {P : Plane → ℝ} (hc : HasCompactSupport P) :
    HasCompactSupport (vorticity P) :=
  (hasCompactSupport_laplacian hc).comp_left (g := fun r : ℝ => r / (2 * Real.pi)) (by simp)

theorem memLp_vorticity {P : Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hc : HasCompactSupport P) (p : ℝ≥0∞) : MemLp (vorticity P) p volume := by
  have hh : MemLp (Laplacian.laplacian P) p volume :=
    (contDiff_laplacian hP).continuous.memLp_of_hasCompactSupport (hasCompactSupport_laplacian hc)
  convert! hh.const_mul (2 * Real.pi)⁻¹ using 1
  funext x
  simp only [vorticity, div_eq_mul_inv, mul_comm]

/-- True Hessian symmetry combines one curl and one divergence pairing
into each component of the Laplacian kernel product. -/
theorem hessian_pairing_coordinates {P : Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) (x k : Plane) :
    Laplacian.laplacian P x * k.re =
      fderiv ℝ (directional P 1) x k + fderiv ℝ (directional P Complex.I) x (perp k) ∧
    Laplacian.laplacian P x * k.im =
      fderiv ℝ (directional P Complex.I) x k - fderiv ℝ (directional P 1) x (perp k) := by
  have hs := (hP.contDiffAt (x := x)).isSymmSndFDerivAt (by
    rw [show minSmoothness ℝ 2 = 2 by norm_num]
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) (1 : Plane) Complex.I
  rw [ConvectionIntegration.fderiv_apply_coordinates (directional P 1) x k,
    ConvectionIntegration.fderiv_apply_coordinates (directional P Complex.I) x (perp k),
    ConvectionIntegration.fderiv_apply_coordinates (directional P Complex.I) x k,
    ConvectionIntegration.fderiv_apply_coordinates (directional P 1) x (perp k)]
  simp only [laplacian_coordinates, fderiv_directional hP, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, perp_re, perp_im]
  rw [hs]
  constructor <;> ring

/-- Four actual absolutely integrable tested identities give the full
vector Green identity at any pole, with the source's unnormalized kernel. -/
theorem integral_kernel_laplacian {P : Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hc : HasCompactSupport P) (x : Plane) :
    Integrable (fun y : Plane => Laplacian.laplacian P y • kernel (y - x)) volume ∧
      (∫ y : Plane, Laplacian.laplacian P y • kernel (y - x)) =
        (-(2 * Real.pi)) • perp (gradient P x) := by
  have hd1 := translated_kernel_distributionally_divergenceFree
    (contDiff_directional hP 1) (hasCompactSupport_directional hc 1) x
  have hdI := translated_kernel_distributionally_divergenceFree
    (contDiff_directional hP Complex.I) (hasCompactSupport_directional hc Complex.I) x
  have hc1 := translated_kernel_distributional_curl
    (contDiff_directional hP 1) (hasCompactSupport_directional hc 1) x
  have hcI := translated_kernel_distributional_curl
    (contDiff_directional hP Complex.I) (hasCompactSupport_directional hc Complex.I) x
  have hpoint (y : Plane) : Laplacian.laplacian P y • kernel (y - x) =
      (fderiv ℝ (directional P 1) y (kernel (y - x)) +
        fderiv ℝ (directional P Complex.I) y (perp (kernel (y - x)))) • (1 : Plane) +
      (fderiv ℝ (directional P Complex.I) y (kernel (y - x)) -
        fderiv ℝ (directional P 1) y (perp (kernel (y - x)))) • Complex.I := by
    have hh := hessian_pairing_coordinates hP y (kernel (y - x))
    apply Complex.ext
    · simpa only [Complex.add_re, Complex.smul_re, Complex.one_re, Complex.I_re,
        smul_eq_mul, mul_one, mul_zero, add_zero] using hh.1
    · simpa only [Complex.add_im, Complex.smul_im, Complex.one_im, Complex.I_im,
        smul_eq_mul, mul_one, mul_zero, zero_add] using hh.2
  have hsum := ((hd1.1.add hcI.1).smul_const (1 : Plane)).add ((hdI.1.sub hc1.1).smul_const Complex.I)
  refine ⟨hsum.congr (Eventually.of_forall fun y => (hpoint y).symm), ?_⟩
  calc
    _ = (∫ y : Plane, (fderiv ℝ (directional P 1) y (kernel (y - x)) +
          fderiv ℝ (directional P Complex.I) y (perp (kernel (y - x)))) • (1 : Plane) +
        (fderiv ℝ (directional P Complex.I) y (kernel (y - x)) -
          fderiv ℝ (directional P 1) y (perp (kernel (y - x)))) • Complex.I) :=
      integral_congr_ae (Eventually.of_forall hpoint)
    _ = ((0 : ℝ) + 2 * Real.pi * directional P Complex.I x) • (1 : Plane) +
        ((0 : ℝ) - 2 * Real.pi * directional P 1 x) • Complex.I := by
      have hh := integral_add ((hd1.1.add hcI.1).smul_const (1 : Plane))
        ((hdI.1.sub hc1.1).smul_const Complex.I)
      simp only [Pi.add_apply, Pi.sub_apply, integral_smul_const] at hh
      rw [integral_add hd1.1 hcI.1, integral_sub hdI.1 hc1.1, hd1.2, hcI.2, hdI.2, hc1.2] at hh
      exact hh
    _ = _ := by
      apply Complex.ext <;>
        simp [Complex.real_smul, perp_re, perp_im, ConvectionIntegration.gradient_re,
          ConvectionIntegration.gradient_im, directional]

/-- The actual manuscript-normalized vorticity Delta P/(2*pi) recovers
J grad P at EVERY point, together with genuine absolute row integrability. -/
theorem canonicalVelocity_vorticity {P : Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hc : HasCompactSupport P) (x : Plane) :
    Integrable (fun y : Plane => vorticity P y • kernel (x - y)) volume ∧
      canonicalVelocity (vorticity P) x = perp (gradient P x) := by
  have hi := integrable_vorticity_smul_kernel (memLp_vorticity hP hc 1) (memLp_vorticity hP hc 3) x
  have hGreen := integral_kernel_laplacian hP hc x
  have hpoint (y : Plane) : vorticity P y • kernel (x - y) =
      (-(2 * Real.pi)⁻¹) • (Laplacian.laplacian P y • kernel (y - x)) := by
    rw [show x - y = -(y - x) by abel, kernel_neg]
    unfold vorticity
    rw [smul_neg, smul_smul, neg_mul, neg_smul, div_eq_mul_inv,
      mul_comm (Laplacian.laplacian P y) (2 * Real.pi)⁻¹]
  refine ⟨hi, ?_⟩
  change (∫ y : Plane, vorticity P y • kernel (x - y)) = _
  calc
    _ = (-(2 * Real.pi)⁻¹) • (∫ y : Plane, Laplacian.laplacian P y • kernel (y - x)) := by
      rw [← integral_smul]
      exact integral_congr_ae (Eventually.of_forall hpoint)
    _ = _ := by
      rw [hGreen.2, smul_smul]
      have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
      simp only [neg_mul_neg, inv_mul_cancel₀ hpi, one_smul]

end EulerLean.Euler.CompactStreamCanonicalRecovery
