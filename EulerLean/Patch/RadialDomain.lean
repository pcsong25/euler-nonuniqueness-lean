import EulerLean.Patch.RadialGreen
import EulerLean.Patch.DiskVelocity

/-!
# Actual positive radial domains and their Green identity

Source: the smooth regularization of the contour formula (7.11), PDF p.82.
The domain is the literal measurable planar set |y|<R(arg y). A continuous
profile bounds that domain inside an actual finite closed ball. Genuine
Lebesgue integrability precedes the nonnegative polar norm transformation
and vector product Fubini. The actual polar inverse identifies arg on the
open angular strip. A real radial substitution proves the factor s*R^2;
no Jacobian or area formula is an input hypothesis.

For a globally C1 positive profile with matching values at -pi and pi,
the actual contour Z(theta)=R(theta)*exp(I*theta) is C1, closed and has
proved determinant det(Z,Z')=R^2. The previously proved parameterized Green
identity therefore becomes a genuine integral over this planar domain.
The generic integral adapters explicitly require a complete Banach target
with its Borel measurable structure. No singular logarithmic boundary
limit, Jordan theorem, contour PDE or full Lemma3.4 is asserted here.
-/

noncomputable section
namespace EulerLean.Patch.RadialDomain
open Set MeasureTheory Metric EulerLean.Euler
open scoped Interval ENNReal

def domain (R : ℝ → ℝ) : Set Plane := {y | ‖y‖ < R (Complex.arg y)}

theorem measurableSet_domain {R : ℝ → ℝ} (hR : Continuous R) : MeasurableSet (domain R) :=
  measurableSet_lt measurable_norm (hR.measurable.comp Complex.measurable_arg)

theorem domain_subset_closedBall {R : ℝ → ℝ} (hR : Continuous R) :
    ∃ M : ℝ, domain R ⊆ closedBall (0 : Plane) M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (K := Icc (-Real.pi) Real.pi) hR.continuousOn
  refine ⟨M, fun y hy => ?_⟩
  rw [mem_closedBall, dist_zero_right]
  exact hy.le.trans (hM (mem_image_of_mem R ⟨(Complex.neg_pi_lt_arg y).le, Complex.arg_le_pi y⟩))

theorem arg_kernelCircle {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    Complex.arg (kernelCircle r θ) = θ := by
  have h := Complex.polarCoord.right_inv (show (r, θ) ∈ Complex.polarCoord.target from ⟨hr, hθ⟩)
  have ha := congrArg Prod.snd h
  simpa only [Complex.polarCoord_apply, polarCoord_symm_eq_kernelCircle] using ha

theorem mem_domain_kernelCircle (R : ℝ → ℝ) {r θ : ℝ}
    (hr : 0 < r) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    kernelCircle r θ ∈ domain R ↔ r < R θ := by
  simp only [domain, mem_ofPred_eq, norm_kernelCircle_eq_abs, abs_of_pos hr, arg_kernelCircle hr hθ]

theorem integrableOn_domain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {R : ℝ → ℝ} (hR : Continuous R) {G : Plane → E} (hG : Continuous G) :
    IntegrableOn G (domain R) volume := by
  obtain ⟨M, hM⟩ := domain_subset_closedBall hR
  exact (hG.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Plane) M)).mono_set hM

theorem polar_integrable_indicator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {R : ℝ → ℝ} (hR : Continuous R) {G : Plane → E} (hG : Continuous G) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • (domain R).indicator G (kernelCircle p.1 p.2))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
  let F := (domain R).indicator G
  have hF : Measurable F := hG.measurable.indicator (measurableSet_domain hR)
  have hi : Integrable F volume := (integrableOn_domain hR hG).integrable_indicator (measurableSet_domain hR)
  have hn := polar_integrable_of_measurable_integrable hF.norm hi.norm
  apply hn.mono' ((measurable_fst.smul
    (hF.comp continuous_uncurry_kernelCircle.measurable)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
  change ‖p.1 • F (kernelCircle p.1 p.2)‖ ≤ p.1 * ‖F (kernelCircle p.1 p.2)‖
  rw [norm_smul, Real.norm_of_nonneg hp.1.le]

theorem integral_domain_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {R : ℝ → ℝ} (hR : Continuous R) (hpos : ∀ θ, 0 < R θ)
    {G : Plane → E} (hG : Continuous G) :
    (∫ y in domain R, G y) =
      ∫ θ in -Real.pi..Real.pi, ∫ r in (0 : ℝ)..R θ, r • G (kernelCircle r θ) := by
  have hp := polar_integrable_indicator hR hG
  rw [← integral_indicator (measurableSet_domain hR), ← Complex.integral_comp_polarCoord_symm
    ((domain R).indicator G)]
  simp only [polarCoord_target, polarCoord_symm_eq_kernelCircle]
  rw [Measure.volume_eq_prod] at hp ⊢
  rw [← setIntegral_prod_swap (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)]
  have hps : IntegrableOn (fun p : ℝ × ℝ => p.2 • (domain R).indicator G (kernelCircle p.2 p.1))
      (Ioo (-Real.pi) Real.pi ×ˢ Ioi (0 : ℝ)) (volume.prod volume) := by
    simpa only [Function.comp_def, Prod.swap] using hp.swap
  simp only [Prod.swap]
  rw [setIntegral_prod _ hps]
  have hang : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
      (∫ r in Ioi (0 : ℝ), r • (domain R).indicator G (kernelCircle r θ)) =
      ∫ r in (0 : ℝ)..R θ, r • G (kernelCircle r θ) := by
    intro θ hθ
    have heq : (fun r : ℝ => r • (domain R).indicator G (kernelCircle r θ)) =ᵐ[
        (volume : Measure ℝ).restrict (Ioi (0 : ℝ))]
        (Ioo (0 : ℝ) (R θ)).indicator (fun r => r • G (kernelCircle r θ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      by_cases hrR : r < R θ
      · rw [indicator_of_mem ((mem_domain_kernelCircle R hr hθ).mpr hrR),
          indicator_of_mem (show r ∈ Ioo (0 : ℝ) (R θ) from ⟨hr, hrR⟩)]
      · rw [indicator_of_notMem (fun h => hrR ((mem_domain_kernelCircle R hr hθ).mp h)),
          smul_zero, indicator_of_notMem (fun h => hrR h.2)]
    rw [integral_congr_ae heq, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hpos θ).le]
  rw [setIntegral_congr_fun measurableSet_Ioo hang,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

def contour (R : ℝ → ℝ) (θ : ℝ) : Plane := R θ • kernelCircle 1 θ

theorem kernelCircle_mul (R s θ : ℝ) :
    kernelCircle (R * s) θ = s • (R • kernelCircle 1 θ) := by
  simp only [kernelCircle, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_one, one_mul]
  ring

theorem integral_domain_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {R : ℝ → ℝ} (hR : Continuous R) (hpos : ∀ θ, 0 < R θ)
    {G : Plane → E} (hG : Continuous G) :
    (∫ y in domain R, G y) =
      ∫ θ in -Real.pi..Real.pi, ∫ s in (0 : ℝ)..1,
        (s * (R θ) ^ 2) • G (s • contour R θ) := by
  rw [integral_domain_polar hR hpos hG]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  have h := intervalIntegral.smul_integral_comp_mul_left
    (fun r : ℝ => r • G (kernelCircle r θ)) (a := 0) (b := 1) (R θ)
  simp only [mul_zero, mul_one] at h
  rw [← h, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [kernelCircle_mul, smul_smul]
  congr 1
  ring

theorem contDiff_contour {R : ℝ → ℝ} (hR : ContDiff ℝ 1 R) : ContDiff ℝ 1 (contour R) := by
  have he : contour R = fun θ => R θ • circleMap 0 1 θ := by
    funext θ
    rw [DiskVelocity.circleMap_eq_kernelCircle]
    rfl
  rw [he]
  exact hR.smul (contDiff_circleMap 0 1)

theorem hasDerivAt_contour {R : ℝ → ℝ} (hR : ContDiff ℝ 1 R) (θ : ℝ) :
    HasDerivAt (contour R)
      (R θ • perp (kernelCircle 1 θ) + deriv R θ • kernelCircle 1 θ) θ := by
  convert! (((hR.differentiable (by norm_num)) θ).hasDerivAt).smul
    (hasDerivAt_kernelCircle 1 θ) using 1

theorem determinant_contour {R : ℝ → ℝ} (hR : ContDiff ℝ 1 R) (θ : ℝ) :
    RadialGreen.determinant (contour R θ) (deriv (contour R) θ) = (R θ) ^ 2 := by
  rw [(hasDerivAt_contour hR θ).deriv]
  have hu := normSq_kernelCircle 1 θ
  rw [normSq_eq_coordinates] at hu
  simp only [one_pow] at hu
  calc
    _ = (R θ) ^ 2 * ((kernelCircle 1 θ).re ^ 2 + (kernelCircle 1 θ).im ^ 2) := by
      simp only [contour, RadialGreen.determinant, Complex.add_re, Complex.add_im,
        Complex.smul_re, Complex.smul_im, smul_eq_mul, perp_re, perp_im]
      ring
    _ = _ := by rw [hu, mul_one]

theorem integral_perp_gradient {F : Plane → ℝ} (hF : ContDiff ℝ 1 F)
    {R : ℝ → ℝ} (hR : ContDiff ℝ 1 R) (hpos : ∀ θ, 0 < R θ)
    (hclose : R Real.pi = R (-Real.pi)) :
    IntegrableOn (fun y => perp (gradient F y)) (domain R) volume ∧
      (∫ y in domain R, perp (gradient F y)) =
        ∫ θ in -Real.pi..Real.pi, F (contour R θ) • deriv (contour R) θ := by
  have hgrad : Continuous (gradient F) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hF.continuous_fderiv (by norm_num))
  have hJ : Continuous (fun y => perp (gradient F y)) := continuous_const.mul hgrad
  refine ⟨integrableOn_domain hR.continuous hJ, ?_⟩
  rw [integral_domain_unit hR.continuous hpos hJ]
  have hZclose : contour R Real.pi = contour R (-Real.pi) := by
    simp [contour, hclose, kernelCircle]
  have hg := RadialGreen.integral_pullback hF (contDiff_contour hR)
    (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos]) hZclose
  simp_rw [determinant_contour hR] at hg
  exact hg

end EulerLean.Patch.RadialDomain
