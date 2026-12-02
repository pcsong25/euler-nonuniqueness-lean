import EulerLean.Euler.PlanarConvection
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Genuine C1 Green identity for a radial pullback

Source: the smooth-log regularization route to the contour identity (7.11),
original PDF p.82. For any real C1 scalar F and closed C1 planar curve Z,
this module proves the actual parameterized surface/line identity on
[0,1] times [a,b]. The true radial and angular derivatives are established
by the chain/product rules. Their joint continuity proves absolute
integrability on the compact rectangle BEFORE product Fubini and FTC.

The identity s det(Z,Z') J grad F(sZ) = partial_s(F(sZ)sZ')
- partial_theta(F(sZ)Z) is genuine real planar derivative algebra. Closed
angular endpoints cancel; no second curve derivative is required.

This leaf proves a parameterized identity, not yet equality with an actual
radial-domain Lebesgue integral. Positive radial graph geometry, the true
polar domain formula, regularized-log application and singular boundary
limit remain separate. No Jordan/divergence or contour PDE oracle occurs.
-/

noncomputable section
namespace EulerLean.Patch.RadialGreen
open Set MeasureTheory Metric
open scoped Interval

def determinant (a b : Plane) : ℝ := a.re * b.im - a.im * b.re

theorem wedge_fderiv (F : Plane → ℝ) (x a b : Plane) :
    fderiv ℝ F x a • b - fderiv ℝ F x b • a =
      determinant a b • perp (gradient F x) := by
  have hd (v : Plane) : fderiv ℝ F x v = inner ℝ (gradient F x) v := by
    rw [← toDual_gradient]
    rfl
  rw [hd, hd]
  apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul, determinant,
    perp_re, perp_im, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im] <;> ring

def radialRate (F : Plane → ℝ) (Z : ℝ → Plane) (p : ℝ × ℝ) : Plane :=
  F (p.1 • Z p.2) • deriv Z p.2 +
    fderiv ℝ F (p.1 • Z p.2) (Z p.2) • (p.1 • deriv Z p.2)

def angularRate (F : Plane → ℝ) (Z : ℝ → Plane) (p : ℝ × ℝ) : Plane :=
  F (p.1 • Z p.2) • deriv Z p.2 +
    fderiv ℝ F (p.1 • Z p.2) (p.1 • deriv Z p.2) • Z p.2

theorem radialRate_sub_angularRate (F : Plane → ℝ) (Z : ℝ → Plane) (s θ : ℝ) :
    radialRate F Z (s, θ) - angularRate F Z (s, θ) =
      (s * determinant (Z θ) (deriv Z θ)) • perp (gradient F (s • Z θ)) := by
  simp only [radialRate, angularRate, add_sub_add_left_eq_sub, map_smul, smul_eq_mul]
  have h := congrArg (fun v : Plane => s • v) (wedge_fderiv F (s • Z θ) (Z θ) (deriv Z θ))
  simpa only [smul_sub, smul_smul, mul_comm] using h

theorem continuous_rates {F : Plane → ℝ} {Z : ℝ → Plane}
    (hF : ContDiff ℝ 1 F) (hZ : ContDiff ℝ 1 Z) :
    Continuous (radialRate F Z) ∧ Continuous (angularRate F Z) := by
  have hFc := hF.continuous
  have hZc := hZ.continuous
  have hZdc := hZ.continuous_deriv_one
  have hDFc := hF.continuous_fderiv (by norm_num)
  have hpos : Continuous (fun p : ℝ × ℝ => p.1 • Z p.2) := continuous_fst.smul (hZc.comp continuous_snd)
  have hval : Continuous (fun p : ℝ × ℝ => F (p.1 • Z p.2) • deriv Z p.2) :=
    (hFc.comp hpos).smul (hZdc.comp continuous_snd)
  exact ⟨hval.add (((hDFc.comp hpos).clm_apply (hZc.comp continuous_snd)).smul
    (continuous_fst.smul (hZdc.comp continuous_snd))),
    hval.add (((hDFc.comp hpos).clm_apply
      (continuous_fst.smul (hZdc.comp continuous_snd))).smul (hZc.comp continuous_snd))⟩

theorem hasDerivAt_radial {F : Plane → ℝ} {Z : ℝ → Plane}
    (hF : ContDiff ℝ 1 F) (s θ : ℝ) :
    HasDerivAt (fun s : ℝ => F (s • Z θ) • (s • deriv Z θ)) (radialRate F Z (s, θ)) s := by
  have hf := ((hF.differentiable (by norm_num)) (s • Z θ)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).smul_const (Z θ))
  convert! hf.smul ((hasDerivAt_id s).smul_const (deriv Z θ)) using 1
  simp only [one_smul, radialRate, Function.comp_apply, id_eq]

theorem hasDerivAt_angular {F : Plane → ℝ} {Z : ℝ → Plane}
    (hF : ContDiff ℝ 1 F) (hZ : ContDiff ℝ 1 Z) (s θ : ℝ) :
    HasDerivAt (fun θ : ℝ => F (s • Z θ) • Z θ) (angularRate F Z (s, θ)) θ := by
  have hz := ((hZ.differentiable (by norm_num)) θ).hasDerivAt
  have hf := ((hF.differentiable (by norm_num)) (s • Z θ)).hasFDerivAt.comp_hasDerivAt θ
    (hz.const_smul s)
  exact hf.smul hz

theorem integrableOn_pullback {F : Plane → ℝ} {Z : ℝ → Plane}
    (hF : ContDiff ℝ 1 F) (hZ : ContDiff ℝ 1 Z) (a b : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ =>
      (p.1 * determinant (Z p.2) (deriv Z p.2)) • perp (gradient F (p.1 • Z p.2)))
      (uIcc (0 : ℝ) 1 ×ˢ uIcc a b) volume := by
  have heq : (fun p : ℝ × ℝ =>
      (p.1 * determinant (Z p.2) (deriv Z p.2)) • perp (gradient F (p.1 • Z p.2))) =
      radialRate F Z - angularRate F Z := by
    funext p
    exact (radialRate_sub_angularRate F Z p.1 p.2).symm
  rw [heq]
  exact (((continuous_rates hF hZ).1.sub (continuous_rates hF hZ).2).continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc))

theorem integral_pullback {F : Plane → ℝ} {Z : ℝ → Plane}
    (hF : ContDiff ℝ 1 F) (hZ : ContDiff ℝ 1 Z) {a b : ℝ} (hab : a ≤ b) (hclose : Z b = Z a) :
    (∫ θ in a..b, ∫ s in (0 : ℝ)..1,
      (s * determinant (Z θ) (deriv Z θ)) • perp (gradient F (s • Z θ))) =
      ∫ θ in a..b, F (Z θ) • deriv Z θ := by
  have hA := (continuous_rates hF hZ).1
  have hB := (continuous_rates hF hZ).2
  have hK : IsCompact (uIcc (0 : ℝ) 1 ×ˢ uIcc a b) := isCompact_uIcc.prod isCompact_uIcc
  have hiA : IntegrableOn (radialRate F Z) (uIoc (0 : ℝ) 1 ×ˢ uIoc a b) volume :=
    (hA.continuousOn.integrableOn_compact hK).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hiB : IntegrableOn (angularRate F Z) (uIoc (0 : ℝ) 1 ×ˢ uIoc a b) volume :=
    (hB.continuousOn.integrableOn_compact hK).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hrad (θ : ℝ) : (∫ s in (0 : ℝ)..1, radialRate F Z (s, θ)) = F (Z θ) • deriv Z θ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_radial hF s θ)
      ((hA.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1)
    simpa only [one_smul, zero_smul, smul_zero, sub_zero] using h
  have hang (s : ℝ) : (∫ θ in a..b, angularRate F Z (s, θ)) = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => hasDerivAt_angular hF hZ s θ)
      ((hB.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    simpa only [hclose, sub_self] using h
  have hzero : (∫ θ in a..b, ∫ s in (0 : ℝ)..1, angularRate F Z (s, θ)) = 0 := by
    rw [← intervalIntegral_intervalIntegral_swap
      (F := fun s θ => angularRate F Z (s, θ)) hiB]
    simp_rw [hang]
    exact intervalIntegral.integral_zero
  have hsub : (∫ θ in a..b, ∫ s in (0 : ℝ)..1,
      radialRate F Z (s, θ) - angularRate F Z (s, θ)) =
      (∫ θ in a..b, ∫ s in (0 : ℝ)..1, radialRate F Z (s, θ)) -
        ∫ θ in a..b, ∫ s in (0 : ℝ)..1, angularRate F Z (s, θ) := by
    simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le zero_le_one]
    apply integral_integral_sub (f := fun p : ℝ × ℝ => radialRate F Z (p.2, p.1))
      (g := fun p : ℝ × ℝ => angularRate F Z (p.2, p.1))
    · simpa only [uIoc_of_le zero_le_one, uIoc_of_le hab, IntegrableOn,
        Measure.volume_eq_prod, Measure.prod_restrict, Function.comp_def, Prod.swap] using hiA.swap
    · simpa only [uIoc_of_le zero_le_one, uIoc_of_le hab, IntegrableOn,
        Measure.volume_eq_prod, Measure.prod_restrict, Function.comp_def, Prod.swap] using hiB.swap
  simp_rw [← radialRate_sub_angularRate]
  rw [hsub, hzero, sub_zero]
  simp_rw [hrad]

end EulerLean.Patch.RadialGreen
