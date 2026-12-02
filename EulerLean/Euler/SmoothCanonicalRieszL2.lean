import EulerLean.Euler.SmoothCanonicalWeakPoisson
import EulerLean.Euler.CanonicalL2Pressure

/-!
# Physical L2 identification of the smooth canonical gradient

Only an actual real smooth compact source rho is supplied. Its coordinate
complex L2 class is constructed from the genuine compact function. The
actual Plancherel double-Riesz operator is transported back through the
proved real Euclidean linear isometry and its measure-preserving volume
identity. The definition riesz takes the real part of this actual class;
no realness of the complex multiplier output is assumed.

Both tested weak-Poisson densities are genuinely integrable before changing
coordinates. The actual physical gradient rows satisfy the same weak
Poisson equations, with the signs proved in SmoothCanonicalWeakPoisson.
Both candidates are genuinely L2 BEFORE WeakHarmonicL2 identifies them.
The real component is +2*pi*R_i1, the imaginary component is -2*pi*R_i0.
The real operator rieszTensor has column i given by (R_i0,R_i1), and the
full actual derivative equals -2*pi*J composed with this tensor on ONE
common conull set, as an equality of continuous linear maps.

The L2 contraction of each actual double-Riesz class gives a scalar physical
gradient entry bound 2*pi*||rho||_2. All source and output norms are finite
from the proved smooth compact and L2 membership facts before toReal is
used. No global L2 membership of K*rho is required. The proof retains the
origin contribution through the actual physical weak curl 2*pi*rho; it does
not replace the full distributional gradient by its off-origin kernel.

This closes a genuine smooth physical L2 multiplier-identification leaf.
General-q CZ estimates, weak type (1,1), the linear large-q constant and the
source uniform L3 pressure estimate remain separate obligations.
-/

noncomputable section
namespace EulerLean.Euler.SmoothCanonicalRieszL2
open Set Filter MeasureTheory PlaneMeasure PDE.Analysis.Fourier
open scoped ENNReal Topology
abbrev Space := EuclideanSpace ℝ (Fin 2)

def basis (i : Fin 2) : Plane := euclideanCoordinates.symm (EuclideanSpace.single i 1)

@[simp] theorem basis_zero : basis 0 = 1 := by
  apply euclideanCoordinates.injective
  ext i
  fin_cases i <;> simp [basis]

@[simp] theorem basis_one : basis 1 = Complex.I := by
  apply euclideanCoordinates.injective
  ext i
  fin_cases i <;> simp [basis]

def sourceClass {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    Lp ℂ 2 (volume : Measure Space) :=
  realTestL2 (CanonicalL2Pressure.contDiff_coordinateTest hρ).continuous
    (CanonicalL2Pressure.hasCompactSupport_coordinateTest hc)

def riesz {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (i j : Fin 2) (x : Plane) : ℝ :=
  (doubleRiesz i j (sourceClass hρ hc) (euclideanCoordinates x)).re

theorem sourceClass_ae {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) :
    (fun x : Plane => sourceClass hρ hc (euclideanCoordinates x)) =ᵐ[volume] fun x => (ρ x : ℂ) := by
  have h := euclideanCoordinates_measurePreserving.quasiMeasurePreserving.ae
    (coeFn_realTestL2 (CanonicalL2Pressure.contDiff_coordinateTest hρ).continuous
      (CanonicalL2Pressure.hasCompactSupport_coordinateTest hc))
  filter_upwards [h] with x hx
  simpa only [sourceClass, CanonicalL2Pressure.coordinateTest, Function.comp_def,
    LinearIsometryEquiv.symm_apply_apply] using hx

theorem memLp_riesz {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) (i j : Fin 2) : MemLp (riesz hρ hc i j) 2 volume :=
  ((Lp.memLp (doubleRiesz i j (sourceClass hρ hc))).re).comp_measurePreserving
    euclideanCoordinates_measurePreserving

theorem norm_sourceClass {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) : ‖sourceClass hρ hc‖ = (eLpNorm ρ 2 volume).toReal := by
  rw [sourceClass, realTestL2, Lp.norm_toLp]
  congr 1
  calc
    _ = eLpNorm (CanonicalL2Pressure.coordinateTest ρ) 2 volume :=
      eLpNorm_congr_norm_ae (Eventually.of_forall fun _ => Complex.norm_real _)
    _ = eLpNorm ρ 2 volume := eLpNorm_comp_measurePreserving
      hρ.continuous.aestronglyMeasurable euclideanCoordinates_symm_measurePreserving

theorem norm_riesz_le {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) (i j : Fin 2) :
    (eLpNorm (riesz hρ hc i j) 2 volume).toReal ≤ (eLpNorm ρ 2 volume).toReal := by
  let R := doubleRiesz i j (sourceClass hρ hc)
  have hR := Lp.memLp R
  have he : eLpNorm (riesz hρ hc i j) 2 volume = eLpNorm (fun y : Space => (R y).re) 2 volume :=
    eLpNorm_comp_measurePreserving hR.re.aestronglyMeasurable euclideanCoordinates_measurePreserving
  rw [he]
  calc
    _ ≤ ‖R‖ := by
      rw [Lp.norm_def]
      exact ENNReal.toReal_mono hR.eLpNorm_ne_top
        (eLpNorm_mono fun y => Complex.abs_re_le_norm _)
    _ ≤ ‖sourceClass hρ hc‖ := norm_doubleRiesz_apply_le i j _
    _ = _ := norm_sourceClass hρ hc

theorem second_partial_coordinateTest {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : Plane) (i j : Fin 2) :
    PDE.iteratedPartialDeriv [i, j] (CanonicalL2Pressure.coordinateTest ψ) (euclideanCoordinates x) =
      fderiv ℝ (fderiv ℝ ψ) x (basis i) (basis j) := by
  rw [CanonicalL2Pressure.second_partial_eq_hessian (CanonicalL2Pressure.contDiff_coordinateTest hψ)]
  have he (k : Fin 2) : EuclideanSpace.single k (1 : ℝ) = euclideanCoordinates (basis k) := by simp [basis]
  rw [he i, he j, CanonicalL2Pressure.hessian_coordinateTest hψ]

theorem weak_poisson {ρ ψ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hcρ : HasCompactSupport ρ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ) (i j : Fin 2) :
    Integrable (fun x : Plane => riesz hρ hcρ i j x * Laplacian.laplacian ψ x) volume ∧
      Integrable (fun x : Plane => ρ x * fderiv ℝ (fderiv ℝ ψ) x (basis i) (basis j)) volume ∧
      (∫ x : Plane, riesz hρ hcρ i j x * Laplacian.laplacian ψ x) =
        -(∫ x : Plane, ρ x * fderiv ℝ (fderiv ℝ ψ) x (basis i) (basis j)) := by
  have h := integrable_and_integral_re_doubleRiesz_mul_laplacian i j (sourceClass hρ hcρ)
    (CanonicalL2Pressure.contDiff_coordinateTest hψ)
    (CanonicalL2Pressure.hasCompactSupport_coordinateTest hcψ)
  have hi₁ := (integrable_euclideanCoordinates_iff _).mpr h.1
  have hi₂ := (integrable_euclideanCoordinates_iff _).mpr h.2.1
  have he₁ : (fun x : Plane => (doubleRiesz i j (sourceClass hρ hcρ) (euclideanCoordinates x)).re *
      PDE.laplacian (CanonicalL2Pressure.coordinateTest ψ) (euclideanCoordinates x)) =
      fun x => riesz hρ hcρ i j x * Laplacian.laplacian ψ x := by
    funext x
    rw [CanonicalL2Pressure.laplacian_coordinateTest hψ]
    rfl
  have he₂ : (fun x : Plane => (sourceClass hρ hcρ (euclideanCoordinates x)).re *
      PDE.iteratedPartialDeriv [i, j] (CanonicalL2Pressure.coordinateTest ψ) (euclideanCoordinates x)) =ᵐ[volume]
      fun x => ρ x * fderiv ℝ (fderiv ℝ ψ) x (basis i) (basis j) := by
    filter_upwards [sourceClass_ae hρ hcρ] with x hx
    rw [hx, Complex.ofReal_re, second_partial_coordinateTest hψ]
  rw [he₁] at hi₁
  refine ⟨hi₁, hi₂.congr he₂, ?_⟩
  calc
    _ = ∫ y : Space, (doubleRiesz i j (sourceClass hρ hcρ) y).re *
        PDE.laplacian (CanonicalL2Pressure.coordinateTest ψ) y := by
      rw [← he₁]
      exact integral_euclideanCoordinates (fun y : Space =>
        (doubleRiesz i j (sourceClass hρ hcρ) y).re *
          PDE.laplacian (CanonicalL2Pressure.coordinateTest ψ) y)
    _ = -(∫ y : Space, (sourceClass hρ hcρ y).re *
        PDE.iteratedPartialDeriv [i, j] (CanonicalL2Pressure.coordinateTest ψ) y) := h.2.2
    _ = -(∫ x : Plane, ρ x * fderiv ℝ (fderiv ℝ ψ) x (basis i) (basis j)) := by
      congr 1
      rw [← integral_euclideanCoordinates]
      exact integral_congr_ae he₂

theorem re_gradient_ae {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) (i : Fin 2) :
    (fun x : Plane => (fderiv ℝ (canonicalVelocity ρ) x (basis i)).re) =ᵐ[volume]
      fun x => (2 * Real.pi) * riesz hρ hc i 1 x := by
  apply WeakHarmonicL2.ae_eq_of_tested_laplacians_eq
    (SmoothCanonicalDivCurl.memLp_two_gradient_row hρ hc Complex.reCLM (basis i))
    ((memLp_riesz hρ hc i 1).const_mul (2 * Real.pi))
  intro ψ hψ hcψ
  have hg := SmoothCanonicalWeakPoisson.re_gradient_test hρ hc hψ hcψ (basis i)
  have hr := weak_poisson hρ hc hψ hcψ i 1
  calc
    _ = -(2 * Real.pi) * ∫ x : Plane, ρ x * fderiv ℝ (fderiv ℝ ψ) x (basis i) Complex.I := hg.2.2
    _ = (2 * Real.pi) * ∫ x : Plane, riesz hρ hc i 1 x * Laplacian.laplacian ψ x := by
      rw [hr.2.2, basis_one]
      ring
    _ = ∫ x : Plane, ((2 * Real.pi) * riesz hρ hc i 1 x) * Laplacian.laplacian ψ x := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => by ring

theorem im_gradient_ae {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) (i : Fin 2) :
    (fun x : Plane => (fderiv ℝ (canonicalVelocity ρ) x (basis i)).im) =ᵐ[volume]
      fun x => -(2 * Real.pi) * riesz hρ hc i 0 x := by
  apply WeakHarmonicL2.ae_eq_of_tested_laplacians_eq
    (SmoothCanonicalDivCurl.memLp_two_gradient_row hρ hc Complex.imCLM (basis i))
    ((memLp_riesz hρ hc i 0).const_mul (-(2 * Real.pi)))
  intro ψ hψ hcψ
  have hg := SmoothCanonicalWeakPoisson.im_gradient_test hρ hc hψ hcψ (basis i)
  have hr := weak_poisson hρ hc hψ hcψ i 0
  calc
    _ = (2 * Real.pi) * ∫ x : Plane, ρ x * fderiv ℝ (fderiv ℝ ψ) x (basis i) 1 := hg.2.2
    _ = -(2 * Real.pi) * ∫ x : Plane, riesz hρ hc i 0 x * Laplacian.laplacian ψ x := by
      rw [hr.2.2, basis_zero]
      ring
    _ = ∫ x : Plane, (-(2 * Real.pi) * riesz hρ hc i 0 x) * Laplacian.laplacian ψ x := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => by ring

theorem norm_re_gradient_le {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) (i : Fin 2) :
    (eLpNorm (fun x : Plane => (fderiv ℝ (canonicalVelocity ρ) x (basis i)).re) 2 volume).toReal ≤
      (2 * Real.pi) * (eLpNorm ρ 2 volume).toReal := by
  rw [eLpNorm_congr_ae (re_gradient_ae hρ hc i)]
  change (eLpNorm ((2 * Real.pi) • riesz hρ hc i 1) 2 volume).toReal ≤ _
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_left (norm_riesz_le hρ hc i 1) (by positivity)

theorem norm_im_gradient_le {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) (i : Fin 2) :
    (eLpNorm (fun x : Plane => (fderiv ℝ (canonicalVelocity ρ) x (basis i)).im) 2 volume).toReal ≤
      (2 * Real.pi) * (eLpNorm ρ 2 volume).toReal := by
  rw [eLpNorm_congr_ae (im_gradient_ae hρ hc i)]
  change (eLpNorm ((-(2 * Real.pi)) • riesz hρ hc i 0) 2 volume).toReal ≤ _
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, norm_neg,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_left (norm_riesz_le hρ hc i 0) (by positivity)

def rieszTensor {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) (x : Plane) : Plane →L[ℝ] Plane :=
  Complex.reCLM.smulRight (riesz hρ hc 0 0 x • (1 : Plane) + riesz hρ hc 0 1 x • Complex.I) +
    Complex.imCLM.smulRight (riesz hρ hc 1 0 x • (1 : Plane) + riesz hρ hc 1 1 x • Complex.I)

theorem fderiv_ae_eq_rotated_rieszTensor {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    fderiv ℝ (canonicalVelocity ρ) =ᵐ[volume]
      fun x => (-(2 * Real.pi)) •
        ((ContinuousLinearMap.mul ℝ Plane Complex.I).comp (rieszTensor hρ hc x)) := by
  filter_upwards [re_gradient_ae hρ hc 0, re_gradient_ae hρ hc 1,
    im_gradient_ae hρ hc 0, im_gradient_ae hρ hc 1] with x hr0 hr1 hi0 hi1
  simp only [basis_zero, basis_one] at hr0 hr1 hi0 hi1
  ext v
  change fderiv ℝ (canonicalVelocity ρ) x v = -(2 * Real.pi) • perp (rieszTensor hρ hc x v)
  rw [JacobianArea.apply_real_basis]
  apply Complex.ext <;>
    simp [rieszTensor, perp_re, perp_im, hr0, hr1, hi0, hi1] <;> ring

end EulerLean.Euler.SmoothCanonicalRieszL2
