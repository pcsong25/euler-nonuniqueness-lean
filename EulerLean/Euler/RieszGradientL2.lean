import EulerLean.Euler.SmoothCanonicalL2Kernel
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# The actual real L2 physical-gradient operator

This constructs a bounded REAL linear map from arbitrary real L2 classes on
`Plane` to L2 classes of real plane operators. It uses the proved Plancherel
double-Riesz maps, actual measure-preserving Euclidean coordinates, and real
parts of their complex outputs. No assertion that those complex outputs are
real is needed. The operator norm is at most `8 * pi`.

Every smooth compact real density is sent to its ACTUAL canonical-velocity
Fréchet derivative, a.e. The row weak-Poisson identities hold for arbitrary
real L2 inputs, with both tested integrabilities proved before their integral
identities. The signs implement `-2*pi*J*R`, where `R_ij` has symbol
`-xi_i*xi_j/|xi|^2`. Thus the origin contribution of the physical gradient is
retained; this is not a principal-value-only definition.

All pointwise conclusions about selected Lp representatives are a.e.
Statements about nonsmooth compact-source off-support kernel representation,
weak type (1,1), finite-q estimates and identification of general rough
canonical derivatives remain separate obligations.
-/

noncomputable section
namespace EulerLean.Euler.RieszGradientL2
open Set Filter MeasureTheory PlaneMeasure PDE.Analysis.Fourier ContinuousLinearMap
open scoped ENNReal Topology
abbrev Space := EuclideanSpace ℝ (Fin 2)
abbrev RealL2 := Lp ℝ 2 (volume : Measure Plane)
abbrev ComplexL2 := Lp ℂ 2 (volume : Measure Space)
abbrev OperatorL2 := Lp (Plane →L[ℝ] Plane) 2 (volume : Measure Plane)

def realCoordinates : RealL2 →L[ℝ] Lp ℝ 2 (volume : Measure Space) :=
  (Lp.compMeasurePreservingₗᵢ ℝ euclideanCoordinates.symm euclideanCoordinates_symm_measurePreserving).toContinuousLinearMap

def sourceClass : RealL2 →L[ℝ] ComplexL2 :=
  (Complex.ofRealCLM.compLpL 2 (volume : Measure Space)).comp realCoordinates

def riesz (i j : Fin 2) : RealL2 →L[ℝ] RealL2 :=
  (Lp.compMeasurePreservingₗᵢ ℝ euclideanCoordinates euclideanCoordinates_measurePreserving).toContinuousLinearMap.comp
    ((Complex.reCLM.compLpL 2 (volume : Measure Space)).comp
      (((doubleRiesz i j).restrictScalars ℝ).comp sourceClass))

theorem norm_sourceClass_le (f : RealL2) : ‖sourceClass f‖ ≤ ‖f‖ := by
  change ‖Complex.ofRealCLM.compLp (realCoordinates f)‖ ≤ ‖f‖
  calc
    _ ≤ ‖Complex.ofRealCLM‖ * ‖realCoordinates f‖ := norm_compLp_le _ _
    _ = ‖f‖ := by
      rw [Complex.ofRealCLM_norm, one_mul]
      exact Lp.norm_compMeasurePreserving f euclideanCoordinates_symm_measurePreserving

theorem norm_riesz_apply_le (i j : Fin 2) (f : RealL2) : ‖riesz i j f‖ ≤ ‖f‖ := by
  change ‖Lp.compMeasurePreserving euclideanCoordinates euclideanCoordinates_measurePreserving
    (Complex.reCLM.compLp (doubleRiesz i j (sourceClass f)))‖ ≤ ‖f‖
  rw [Lp.norm_compMeasurePreserving]
  calc
    _ ≤ ‖Complex.reCLM‖ * ‖doubleRiesz i j (sourceClass f)‖ := norm_compLp_le _ _
    _ = ‖doubleRiesz i j (sourceClass f)‖ := by simp
    _ ≤ ‖sourceClass f‖ := norm_doubleRiesz_apply_le i j _
    _ ≤ ‖f‖ := norm_sourceClass_le f

theorem norm_riesz_le (i j : Fin 2) : ‖riesz i j‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul] using norm_riesz_apply_le i j f

def coordinateDual (i : Fin 2) : Plane →L[ℝ] ℝ := if i = 0 then Complex.reCLM else Complex.imCLM

def rankMap (i j : Fin 2) : ℝ →L[ℝ] (Plane →L[ℝ] Plane) :=
  (smulRightL ℝ Plane Plane (coordinateDual i)).comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (SmoothCanonicalRieszL2.basis j))

theorem norm_rankMap_apply (i j : Fin 2) (c : ℝ) : ‖rankMap i j c‖ = ‖c‖ := by
  fin_cases i <;> fin_cases j <;>
    simp [rankMap, coordinateDual, ContinuousLinearMap.norm_smulRight_apply]

theorem norm_rankMap_le (i j : Fin 2) : ‖rankMap i j‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro c
  rw [norm_rankMap_apply, one_mul]

def rankOperator (i j : Fin 2) : RealL2 →L[ℝ] OperatorL2 :=
  (rankMap i j).compLpL 2 (volume : Measure Plane)

theorem norm_rankOperator_le (i j : Fin 2) : ‖rankOperator i j‖ ≤ 1 :=
  (norm_compLpL_le (rankMap i j)).trans (norm_rankMap_le i j)

def term (i j k : Fin 2) : RealL2 →L[ℝ] OperatorL2 := (rankOperator i j).comp (riesz i k)

theorem norm_term_le (i j k : Fin 2) : ‖term i j k‖ ≤ 1 := by
  calc
    _ ≤ ‖rankOperator i j‖ * ‖riesz i k‖ := (rankOperator i j).opNorm_comp_le (riesz i k)
    _ ≤ 1 * 1 := mul_le_mul (norm_rankOperator_le i j) (norm_riesz_le i k)
      (norm_nonneg _) zero_le_one
    _ = _ := by norm_num

def operator : RealL2 →L[ℝ] OperatorL2 :=
  (2 * Real.pi) • (term 0 0 1 + term 1 0 1) -
    (2 * Real.pi) • (term 0 1 0 + term 1 1 0)

theorem norm_operator_le : ‖operator‖ ≤ 8 * Real.pi := by
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  have h1 : ‖term 0 0 1 + term 1 0 1‖ ≤ 2 := by
    have h := norm_add_le (term 0 0 1) (term 1 0 1)
    linarith [norm_term_le 0 0 1, norm_term_le 1 0 1]
  have h2 : ‖term 0 1 0 + term 1 1 0‖ ≤ 2 := by
    have h := norm_add_le (term 0 1 0) (term 1 1 0)
    linarith [norm_term_le 0 1 0, norm_term_le 1 1 0]
  calc
    _ ≤ ‖(2 * Real.pi) • (term 0 0 1 + term 1 0 1)‖ +
        ‖(2 * Real.pi) • (term 0 1 0 + term 1 1 0)‖ := by
      change ‖(2 * Real.pi) • (term 0 0 1 + term 1 0 1) -
        (2 * Real.pi) • (term 0 1 0 + term 1 1 0)‖ ≤ _
      exact norm_sub_le ((2 * Real.pi) • (term 0 0 1 + term 1 0 1))
        ((2 * Real.pi) • (term 0 1 0 + term 1 1 0))
    _ ≤ (2 * Real.pi) * ‖term 0 0 1 + term 1 0 1‖ +
        (2 * Real.pi) * ‖term 0 1 0 + term 1 1 0‖ := by
      simpa only [Real.norm_of_nonneg hπ] using
        add_le_add (ContinuousLinearMap.opNorm_smul_le (2 * Real.pi) (term 0 0 1 + term 1 0 1))
          (ContinuousLinearMap.opNorm_smul_le (2 * Real.pi) (term 0 1 0 + term 1 1 0))
    _ ≤ (2 * Real.pi) * 2 + (2 * Real.pi) * 2 :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hπ) (mul_le_mul_of_nonneg_left h2 hπ)
    _ = _ := by ring

theorem norm_operator_apply_le (f : RealL2) : ‖operator f‖ ≤ (8 * Real.pi) * ‖f‖ :=
  (operator.le_opNorm f).trans (mul_le_mul_of_nonneg_right norm_operator_le (norm_nonneg _))

theorem operator_add (f g : RealL2) : operator (f + g) = operator f + operator g := map_add _ _ _

theorem operator_smul (c : ℝ) (f : RealL2) : operator (c • f) = c • operator f := map_smul _ _ _

theorem sourceClass_euclidean_ae (f : RealL2) :
    (sourceClass f : Space → ℂ) =ᵐ[volume] fun y => (f (euclideanCoordinates.symm y) : ℂ) := by
  have hr : (realCoordinates f : Space → ℝ) =ᵐ[volume] fun y => f (euclideanCoordinates.symm y) :=
    Lp.coeFn_compMeasurePreserving f euclideanCoordinates_symm_measurePreserving
  have hc : (sourceClass f : Space → ℂ) =ᵐ[volume] fun y => ((realCoordinates f y : ℝ) : ℂ) :=
    Complex.ofRealCLM.coeFn_compLpL (realCoordinates f)
  filter_upwards [hr, hc] with y hr hc
  rw [hc, hr]

theorem sourceClass_plane_ae (f : RealL2) :
    (fun x : Plane => sourceClass f (euclideanCoordinates x)) =ᵐ[volume] fun x => (f x : ℂ) := by
  have h := euclideanCoordinates_measurePreserving.quasiMeasurePreserving.ae (sourceClass_euclidean_ae f)
  filter_upwards [h] with x hx
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hx

theorem coeFn_riesz (i j : Fin 2) (f : RealL2) :
    (riesz i j f : Plane → ℝ) =ᵐ[volume]
      fun x => (doubleRiesz i j (sourceClass f) (euclideanCoordinates x)).re := by
  let R := doubleRiesz i j (sourceClass f)
  have hr : (Complex.reCLM.compLp R : Space → ℝ) =ᵐ[volume] fun y => (R y).re :=
    Complex.reCLM.coeFn_compLp R
  have hp := euclideanCoordinates_measurePreserving.quasiMeasurePreserving.ae hr
  have hc := Lp.coeFn_compMeasurePreserving (Complex.reCLM.compLp R) euclideanCoordinates_measurePreserving
  filter_upwards [hc, hp] with x hx hy
  exact hx.trans hy

theorem weak_poisson (i j : Fin 2) (f : RealL2) {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun x : Plane => riesz i j f x * Laplacian.laplacian ψ x) volume ∧
      Integrable (fun x : Plane => f x * fderiv ℝ (fderiv ℝ ψ) x
        (SmoothCanonicalRieszL2.basis i) (SmoothCanonicalRieszL2.basis j)) volume ∧
      (∫ x : Plane, riesz i j f x * Laplacian.laplacian ψ x) =
        -(∫ x : Plane, f x * fderiv ℝ (fderiv ℝ ψ) x
          (SmoothCanonicalRieszL2.basis i) (SmoothCanonicalRieszL2.basis j)) := by
  have h := integrable_and_integral_re_doubleRiesz_mul_laplacian i j (sourceClass f)
    (CanonicalL2Pressure.contDiff_coordinateTest hψ)
    (CanonicalL2Pressure.hasCompactSupport_coordinateTest hcψ)
  have hi₁ := (integrable_euclideanCoordinates_iff _).mpr h.1
  have hi₂ := (integrable_euclideanCoordinates_iff _).mpr h.2.1
  have he₁ : (fun x : Plane => (doubleRiesz i j (sourceClass f) (euclideanCoordinates x)).re *
      PDE.laplacian (CanonicalL2Pressure.coordinateTest ψ) (euclideanCoordinates x)) =ᵐ[volume]
      fun x => riesz i j f x * Laplacian.laplacian ψ x := by
    filter_upwards [coeFn_riesz i j f] with x hx
    rw [CanonicalL2Pressure.laplacian_coordinateTest hψ, hx]
  have he₂ : (fun x : Plane => (sourceClass f (euclideanCoordinates x)).re *
      PDE.iteratedPartialDeriv [i, j] (CanonicalL2Pressure.coordinateTest ψ) (euclideanCoordinates x)) =ᵐ[volume]
      fun x => f x * fderiv ℝ (fderiv ℝ ψ) x
        (SmoothCanonicalRieszL2.basis i) (SmoothCanonicalRieszL2.basis j) := by
    filter_upwards [sourceClass_plane_ae f] with x hx
    rw [hx, Complex.ofReal_re, SmoothCanonicalRieszL2.second_partial_coordinateTest hψ]
  refine ⟨hi₁.congr he₁, hi₂.congr he₂, ?_⟩
  calc
    _ = ∫ x : Plane, (doubleRiesz i j (sourceClass f) (euclideanCoordinates x)).re *
        PDE.laplacian (CanonicalL2Pressure.coordinateTest ψ) (euclideanCoordinates x) := integral_congr_ae he₁.symm
    _ = ∫ y : Space, (doubleRiesz i j (sourceClass f) y).re *
        PDE.laplacian (CanonicalL2Pressure.coordinateTest ψ) y :=
      integral_euclideanCoordinates (fun y : Space => (doubleRiesz i j (sourceClass f) y).re *
        PDE.laplacian (CanonicalL2Pressure.coordinateTest ψ) y)
    _ = -(∫ y : Space, (sourceClass f y).re *
        PDE.iteratedPartialDeriv [i, j] (CanonicalL2Pressure.coordinateTest ψ) y) := h.2.2
    _ = -(∫ x : Plane, f x * fderiv ℝ (fderiv ℝ ψ) x
        (SmoothCanonicalRieszL2.basis i) (SmoothCanonicalRieszL2.basis j)) := by
      congr 1
      rw [← integral_euclideanCoordinates]
      exact integral_congr_ae he₂

def applyFunction {f : Plane → ℝ} (hf : MemLp f 2 volume) : OperatorL2 := operator (hf.toLp f)

theorem memLp_applyFunction {f : Plane → ℝ} (hf : MemLp f 2 volume) :
    MemLp (applyFunction hf : Plane → Plane →L[ℝ] Plane) 2 volume := Lp.memLp _

theorem norm_applyFunction_le {f : Plane → ℝ} (hf : MemLp f 2 volume) :
    ‖applyFunction hf‖ ≤ (8 * Real.pi) * (eLpNorm f 2 volume).toReal := by
  change ‖operator (hf.toLp f)‖ ≤ _
  simpa only [Lp.norm_toLp] using norm_operator_apply_le (hf.toLp f)

def pointwise (f : RealL2) (x : Plane) : Plane →L[ℝ] Plane :=
  (2 * Real.pi) • (rankMap 0 0 (riesz 0 1 f x) + rankMap 1 0 (riesz 1 1 f x)) -
    (2 * Real.pi) • (rankMap 0 1 (riesz 0 0 f x) + rankMap 1 1 (riesz 1 0 f x))

theorem coeFn_term (i j k : Fin 2) (f : RealL2) :
    (term i j k f : Plane → Plane →L[ℝ] Plane) =ᵐ[volume] fun x => rankMap i j (riesz i k f x) :=
  (rankMap i j).coeFn_compLpL (riesz i k f)

theorem coeFn_operator (f : RealL2) : (operator f : Plane → Plane →L[ℝ] Plane) =ᵐ[volume] pointwise f := by
  let c : ℝ := 2 * Real.pi
  let A := term 0 0 1 f
  let B := term 1 0 1 f
  let C := term 0 1 0 f
  let D := term 1 1 0 f
  have h0 := Lp.coeFn_sub (c • (A + B)) (c • (C + D))
  have h1 := Lp.coeFn_smul c (A + B)
  have h2 := Lp.coeFn_smul c (C + D)
  have h3 := Lp.coeFn_add A B
  have h4 := Lp.coeFn_add C D
  filter_upwards [h0, h1, h2, h3, h4, coeFn_term 0 0 1 f, coeFn_term 1 0 1 f,
    coeFn_term 0 1 0 f, coeFn_term 1 1 0 f] with x hx0 hx1 hx2 hx3 hx4 hA hB hC hD
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply] at hx0 hx1 hx2 hx3 hx4
  change ((c • (A + B) - c • (C + D)) : OperatorL2) x = _
  rw [hx0, hx1, hx2, hx3, hx4]
  change c • (A x + B x) - c • (C x + D x) = _
  rw [hA, hB, hC, hD]
  rfl

theorem sourceClass_toLp_smooth {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (h2 : MemLp ρ 2 volume) :
    sourceClass (h2.toLp ρ) = SmoothCanonicalRieszL2.sourceClass hρ hc := by
  have hold : (SmoothCanonicalRieszL2.sourceClass hρ hc : Space → ℂ) =ᵐ[volume]
      fun y => (CanonicalL2Pressure.coordinateTest ρ y : ℂ) :=
    coeFn_realTestL2 (CanonicalL2Pressure.contDiff_coordinateTest hρ).continuous
      (CanonicalL2Pressure.hasCompactSupport_coordinateTest hc)
  have hρrep := euclideanCoordinates_symm_measurePreserving.quasiMeasurePreserving.ae h2.coeFn_toLp
  apply Lp.ext
  filter_upwards [sourceClass_euclidean_ae (h2.toLp ρ), hρrep, hold] with y hn hy ho
  rw [hn, hy, ho]
  rfl

theorem riesz_toLp_smooth_ae {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (h2 : MemLp ρ 2 volume) (i j : Fin 2) :
    (riesz i j (h2.toLp ρ) : Plane → ℝ) =ᵐ[volume] SmoothCanonicalRieszL2.riesz hρ hc i j := by
  filter_upwards [coeFn_riesz i j (h2.toLp ρ)] with x hx
  rw [sourceClass_toLp_smooth hρ hc h2] at hx
  exact hx

theorem applyFunction_smooth_ae {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    (applyFunction (hρ.continuous.memLp_of_hasCompactSupport hc : MemLp ρ 2 volume) :
      Plane → Plane →L[ℝ] Plane) =ᵐ[volume] fderiv ℝ (canonicalVelocity ρ) := by
  let h2 : MemLp ρ 2 volume := hρ.continuous.memLp_of_hasCompactSupport hc
  filter_upwards [coeFn_operator (h2.toLp ρ), riesz_toLp_smooth_ae hρ hc h2 0 0,
    riesz_toLp_smooth_ae hρ hc h2 0 1, riesz_toLp_smooth_ae hρ hc h2 1 0,
    riesz_toLp_smooth_ae hρ hc h2 1 1,
    SmoothCanonicalRieszL2.re_gradient_ae hρ hc 0, SmoothCanonicalRieszL2.re_gradient_ae hρ hc 1,
    SmoothCanonicalRieszL2.im_gradient_ae hρ hc 0, SmoothCanonicalRieszL2.im_gradient_ae hρ hc 1]
    with x hop h00 h01 h10 h11 hr0 hr1 hi0 hi1
  simp only [SmoothCanonicalRieszL2.basis_zero, SmoothCanonicalRieszL2.basis_one] at hr0 hr1 hi0 hi1
  change (operator (h2.toLp ρ) : Plane → Plane →L[ℝ] Plane) x = _
  rw [hop]
  ext v
  rw [JacobianArea.apply_real_basis (fderiv ℝ (canonicalVelocity ρ) x) v]
  apply Complex.ext <;>
    simp [pointwise, rankMap, coordinateDual, h00, h01, h10, h11,
      hr0, hr1, hi0, hi1, ContinuousLinearMap.smulRight_apply] <;> ring

theorem pointwise_re (f : RealL2) (x : Plane) (i : Fin 2) :
    (pointwise f x (SmoothCanonicalRieszL2.basis i)).re = (2 * Real.pi) * riesz i 1 f x := by
  fin_cases i <;> simp [pointwise, rankMap, coordinateDual]

theorem pointwise_im (f : RealL2) (x : Plane) (i : Fin 2) :
    (pointwise f x (SmoothCanonicalRieszL2.basis i)).im = -(2 * Real.pi) * riesz i 0 f x := by
  fin_cases i <;> simp [pointwise, rankMap, coordinateDual]

theorem re_operator_weak_poisson (i : Fin 2) (f : RealL2) {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x : Plane => (operator f x (SmoothCanonicalRieszL2.basis i)).re * Laplacian.laplacian ψ x) volume ∧
      Integrable (fun x : Plane => f x * fderiv ℝ (fderiv ℝ ψ) x (SmoothCanonicalRieszL2.basis i) Complex.I) volume ∧
      (∫ x : Plane, (operator f x (SmoothCanonicalRieszL2.basis i)).re * Laplacian.laplacian ψ x) =
        -(2 * Real.pi) * ∫ x : Plane, f x * fderiv ℝ (fderiv ℝ ψ) x (SmoothCanonicalRieszL2.basis i) Complex.I := by
  have h := weak_poisson i 1 f hψ hc
  have he : (fun x : Plane => (operator f x (SmoothCanonicalRieszL2.basis i)).re * Laplacian.laplacian ψ x) =ᵐ[volume]
      fun x => (2 * Real.pi) * (riesz i 1 f x * Laplacian.laplacian ψ x) := by
    filter_upwards [coeFn_operator f] with x hx
    rw [hx, pointwise_re]
    ring
  refine ⟨(h.1.const_mul (2 * Real.pi)).congr he.symm,
    by simpa only [SmoothCanonicalRieszL2.basis_one] using h.2.1, ?_⟩
  rw [integral_congr_ae he, integral_const_mul, h.2.2, SmoothCanonicalRieszL2.basis_one]
  ring

theorem im_operator_weak_poisson (i : Fin 2) (f : RealL2) {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x : Plane => (operator f x (SmoothCanonicalRieszL2.basis i)).im * Laplacian.laplacian ψ x) volume ∧
      Integrable (fun x : Plane => f x * fderiv ℝ (fderiv ℝ ψ) x (SmoothCanonicalRieszL2.basis i) 1) volume ∧
      (∫ x : Plane, (operator f x (SmoothCanonicalRieszL2.basis i)).im * Laplacian.laplacian ψ x) =
        (2 * Real.pi) * ∫ x : Plane, f x * fderiv ℝ (fderiv ℝ ψ) x (SmoothCanonicalRieszL2.basis i) 1 := by
  have h := weak_poisson i 0 f hψ hc
  have he : (fun x : Plane => (operator f x (SmoothCanonicalRieszL2.basis i)).im * Laplacian.laplacian ψ x) =ᵐ[volume]
      fun x => -(2 * Real.pi) * (riesz i 0 f x * Laplacian.laplacian ψ x) := by
    filter_upwards [coeFn_operator f] with x hx
    rw [hx, pointwise_im]
    ring
  refine ⟨(h.1.const_mul (-(2 * Real.pi))).congr he.symm,
    by simpa only [SmoothCanonicalRieszL2.basis_zero] using h.2.1, ?_⟩
  rw [integral_congr_ae he, integral_const_mul, h.2.2, SmoothCanonicalRieszL2.basis_zero]
  ring

end EulerLean.Euler.RieszGradientL2
