import EulerLean.Euler.CompactConvolutionLp

/-!
# Actual directional derivatives of compact-kernel Lp convolutions

Primary mathlib differentiates the genuine convolution with the derivative
on the compact kernel. The operator-valued integrand is integrable before
evaluation is passed through its actual Bochner integral. Every direction,
point (including zero), and signed real smooth compact kernel is allowed.
No regularity of the Lp datum is assumed. The standalone directional kernel
is the actual real Frechet derivative, with smoothness and support proved.
All target spaces are complete. No private proof or WIP residual is imported.
-/

noncomputable section

namespace EulerLean.Euler.ConvolutionDirectionalDerivative

open Set Filter MeasureTheory ContinuousLinearMap CompactConvolutionLp
open scoped Topology ENNReal Convolution

def directionalKernel (ρ : Plane → ℝ) (v x : Plane) : ℝ := fderiv ℝ ρ x v

theorem contDiff_directionalKernel {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (v : Plane) : ContDiff ℝ (⊤ : ℕ∞) (directionalKernel ρ v) :=
  ((contDiff_infty_iff_fderiv.mp hρ).2).clm_apply contDiff_const

theorem tsupport_directionalKernel_subset (ρ : Plane → ℝ) (v : Plane) :
    tsupport (directionalKernel ρ v) ⊆ tsupport ρ :=
  tsupport_fderiv_apply_subset ℝ v

theorem hasCompactSupport_directionalKernel {ρ : Plane → ℝ} (hc : HasCompactSupport ρ)
    (v : Plane) : HasCompactSupport (directionalKernel ρ v) := hc.fderiv_apply ℝ v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The genuine operator-valued convolution, not an assigned derivative. -/
def derivative [CompleteSpace E] (ρ : Plane → ℝ) (f : Plane → E) : Plane → Plane →L[ℝ] E :=
  fderiv ℝ ρ ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).precompL Plane, volume] f

theorem integrable_derivative_integrand [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Plane → E}
    (hf : MemLp f p volume) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    Integrable (fun y : Plane =>
      (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).precompL Plane (fderiv ℝ ρ y) (f (x - y))) volume :=
  (hc.fderiv ℝ).convolutionExists_left _ (hρ.continuous_fderiv (by simp))
    (hf.locallyIntegrable hp) x

theorem integrable_directional_integrand [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Plane → E}
    (hf : MemLp f p volume) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x v : Plane) :
    Integrable (fun y : Plane => fderiv ℝ ρ y v • f (x - y)) volume :=
  integrable_integrand hp hf (contDiff_directionalKernel hρ v)
    (hasCompactSupport_directionalKernel hc v) x

theorem hasFDerivAt_convolve [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Plane → E}
    (hf : MemLp f p volume) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    HasFDerivAt (convolve ρ f) (derivative ρ f x) x :=
  hc.hasFDerivAt_convolution_left _ (hρ.of_le (by simp)) (hf.locallyIntegrable hp) x

theorem fderiv_convolve [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Plane → E}
    (hf : MemLp f p volume) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    fderiv ℝ (convolve ρ f) x = derivative ρ f x :=
  (hasFDerivAt_convolve hp hf hρ hc x).fderiv

theorem derivative_apply_eq_convolve [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Plane → E}
    (hf : MemLp f p volume) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x v : Plane) :
    derivative ρ f x v = convolve (directionalKernel ρ v) f x := by
  change (∫ y : Plane,
    (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).precompL Plane (fderiv ℝ ρ y) (f (x - y))) v = _
  rw [ContinuousLinearMap.integral_apply (integrable_derivative_integrand hp hf hρ hc x)]
  rfl

/-- Every actual spatial directional derivative puts the derivative on
the smooth compact kernel, with the expected positive sign. -/
theorem fderiv_convolve_apply [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Plane → E}
    (hf : MemLp f p volume) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x v : Plane) :
    fderiv ℝ (convolve ρ f) x v = convolve (directionalKernel ρ v) f x := by
  rw [fderiv_convolve hp hf hρ hc x]
  exact derivative_apply_eq_convolve hp hf hρ hc x v

/-- Iteration still differentiates only the actual kernel, never the Lp datum. -/
theorem fderiv_fderiv_convolve_apply [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Plane → E}
    (hf : MemLp f p volume) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x v w : Plane) :
    fderiv ℝ (fun y => fderiv ℝ (convolve ρ f) y v) x w =
      convolve (directionalKernel (directionalKernel ρ v) w) f x := by
  have heq : (fun y => fderiv ℝ (convolve ρ f) y v) = convolve (directionalKernel ρ v) f :=
    funext fun y => fderiv_convolve_apply hp hf hρ hc y v
  rw [heq]
  exact fderiv_convolve_apply hp hf (contDiff_directionalKernel hρ v)
    (hasCompactSupport_directionalKernel hc v) x w

/-- At finite real p≥1 the actual directional derivative is itself in Lp,
with the genuine L1 directional-kernel Young bound. -/
theorem directional_derivative_memLp_and_bound [CompleteSpace E] {p : ℝ} (hp : 1 ≤ p) {f : Plane → E}
    (hf : MemLp f (ENNReal.ofReal p) volume) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (v : Plane) :
    MemLp (fun x => fderiv ℝ (convolve ρ f) x v) (ENNReal.ofReal p) volume ∧
      (eLpNorm (fun x => fderiv ℝ (convolve ρ f) x v) (ENNReal.ofReal p) volume).toReal ≤
        (eLpNorm (directionalKernel ρ v) 1 volume).toReal *
          (eLpNorm f (ENNReal.ofReal p) volume).toReal := by
  have hp' : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have heq : (fun x => fderiv ℝ (convolve ρ f) x v) = convolve (directionalKernel ρ v) f :=
    funext fun x => fderiv_convolve_apply hp' hf hρ hc x v
  rw [heq]
  exact ⟨memLp_convolve hp hf (contDiff_directionalKernel hρ v) (hasCompactSupport_directionalKernel hc v),
    norm_convolve_le hp hf (contDiff_directionalKernel hρ v) (hasCompactSupport_directionalKernel hc v)⟩

end EulerLean.Euler.ConvolutionDirectionalDerivative
