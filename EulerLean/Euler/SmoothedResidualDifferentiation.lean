import EulerLean.Euler.SmoothedResidual
import EulerLean.Euler.ConvolutionDirectionalDerivative

/-!
# Genuine differentiation and coordinate testing of the smoothed residual

The actual convolution derivative is used for each L6/L2 term. Real linear
coordinates commute with the actual Bochner integral only after genuine
integrability, including in the reflected spatial variables. No div/curl
or momentum identity is assumed or inferred here.
-/

noncomputable section

namespace EulerLean.Euler.SmoothedResidualDifferentiation

open Set Filter MeasureTheory CompactConvolutionLp SmoothedResidual
open scoped ENNReal Convolution

theorem integrable_reflected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Plane → E} (hf : MemLp f p volume)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    Integrable (fun y => ρ (x - y) • f y) volume := by
  have hi := ((volume : Measure Plane).measurePreserving_sub_left x).integrable_comp_of_integrable
    (CompactConvolutionLp.integrable_integrand hp hf hρ hc x)
  simpa only [Function.comp_def, sub_sub_cancel] using hi

theorem linear_convolve_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Plane → E} (hf : MemLp f p volume)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (l : E →L[ℝ] ℝ) (x : Plane) :
    Integrable (fun y => ρ (x - y) * l (f y)) volume ∧
      l (convolve ρ f x) = ∫ y, ρ (x - y) * l (f y) := by
  have hi := integrable_reflected hp hf hρ hc x
  have hl := l.integrable_comp hi
  refine ⟨by simpa only [map_smul, smul_eq_mul] using hl, ?_⟩
  simp only [convolve, convolution_eq_swap]
  change l (∫ y, ρ (x - y) • f y) = _
  rw [← l.integral_comp_comm hi]
  simp only [map_smul, smul_eq_mul]

theorem fderiv_residual_apply {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) {A B₁ Bᵢ : Plane → Plane}
    (hA : MemLp A 6 volume) (hB₁ : MemLp B₁ 2 volume) (hBᵢ : MemLp Bᵢ 2 volume)
    (x v : Plane) :
    fderiv ℝ (SmoothedResidual.residual ρ A B₁ Bᵢ) x v =
      convolve (directionalKernel ρ v) A x -
        convolve (directionalKernel (directionalKernel ρ 1) v) B₁ x -
        convolve (directionalKernel (directionalKernel ρ Complex.I) v) Bᵢ x := by
  have hha := ConvolutionDirectionalDerivative.hasFDerivAt_convolve (by norm_num : (1 : ℝ≥0∞) ≤ 6)
    hA hρ hc x
  have hhb := ConvolutionDirectionalDerivative.hasFDerivAt_convolve (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hB₁ (contDiff_directionalKernel hρ 1) (hasCompactSupport_directionalKernel hc 1) x
  have hhi := ConvolutionDirectionalDerivative.hasFDerivAt_convolve (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hBᵢ (contDiff_directionalKernel hρ Complex.I) (hasCompactSupport_directionalKernel hc Complex.I) x
  change fderiv ℝ (convolve ρ A - convolve (directionalKernel ρ 1) B₁ -
    convolve (directionalKernel ρ Complex.I) Bᵢ) x v = _
  rw [((hha.sub hhb).sub hhi).fderiv]
  simp only [sub_apply]
  rw [ConvolutionDirectionalDerivative.derivative_apply_eq_convolve (by norm_num : (1 : ℝ≥0∞) ≤ 6)
    hA hρ hc x v,
    ConvolutionDirectionalDerivative.derivative_apply_eq_convolve (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      hB₁ (contDiff_directionalKernel hρ 1) (hasCompactSupport_directionalKernel hc 1) x v,
    ConvolutionDirectionalDerivative.derivative_apply_eq_convolve (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      hBᵢ (contDiff_directionalKernel hρ Complex.I) (hasCompactSupport_directionalKernel hc Complex.I) x v]
  rfl

theorem fderiv_directionalKernel_apply {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (x v w : Plane) :
    fderiv ℝ (directionalKernel ρ v) x w = fderiv ℝ (fderiv ℝ ρ) x w v := by
  have hd := ((contDiff_infty_iff_fderiv.mp hρ).2.differentiable (by simp) x).hasFDerivAt
  have he := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hd
  exact congrArg (fun L : Plane →L[ℝ] ℝ => L w) he.fderiv

theorem directionalKernel_comm {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (v w : Plane) : directionalKernel (directionalKernel ρ v) w =
      directionalKernel (directionalKernel ρ w) v := by
  funext x
  change fderiv ℝ (directionalKernel ρ v) x w = fderiv ℝ (directionalKernel ρ w) x v
  rw [fderiv_directionalKernel_apply hρ, fderiv_directionalKernel_apply hρ]
  have h2 : ContDiff ℝ 2 ρ := hρ.of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  exact h2.contDiffAt.isSymmSndFDerivAt (by norm_num) w v

/-- The actual directional derivative is the same residual with the
directionally differentiated kernel. Mixed derivatives commute genuinely. -/
theorem fderiv_residual_eq_directionalKernel {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    {A B₁ Bᵢ : Plane → Plane} (hA : MemLp A 6 volume)
    (hB₁ : MemLp B₁ 2 volume) (hBᵢ : MemLp Bᵢ 2 volume) (x v : Plane) :
    fderiv ℝ (SmoothedResidual.residual ρ A B₁ Bᵢ) x v =
      SmoothedResidual.residual (directionalKernel ρ v) A B₁ Bᵢ x := by
  rw [fderiv_residual_apply hρ hc hA hB₁ hBᵢ x v,
    directionalKernel_comm hρ 1 v, directionalKernel_comm hρ Complex.I v]
  rfl

end EulerLean.Euler.SmoothedResidualDifferentiation
