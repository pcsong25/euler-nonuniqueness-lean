import EulerLean.Euler.MollifierApproximation
import EulerLean.Euler.CanonicalLogLipschitz
import EulerLean.Euler.KernelDivergence

/-!
# The actual smooth regularized Biot–Savart kernels

The original kernel is singular and only locally integrable. Compact smooth
convolution therefore supplies spatial smoothness directly; no bounded or
continuous-original-field mollification adapter is applied to K. The actual
convolution equals canonicalVelocity(ρ), and evaluating its derivative on the
real basis gives canonicalVelocity(Dρ(1)) and canonicalVelocity(Dρ(i)). The
proved near/far estimates give finite global speed and derivative bounds.
The whole-plane weak divergence identity, including the origin, gives trace
zero. Smooth measure-preserving flows are constructed only after these facts.
-/

noncomputable section

namespace EulerLean.Euler.RegularizedKernel

open Set Filter MeasureTheory ContinuousLinearMap PDE.Analysis.ODE
open scoped Convolution ENNReal Topology

def regularized (ρ : Plane → ℝ) : Plane → Plane :=
  ρ ⋆[lsmul ℝ ℝ, volume] kernel

def gradient (ρ : Plane → ℝ) : Plane → Plane →L[ℝ] Plane :=
  fderiv ℝ ρ ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Plane, volume] kernel

theorem regularized_eq_canonicalVelocity (ρ : Plane → ℝ) :
    regularized ρ = canonicalVelocity ρ := rfl

/-- The real scalar multiplication is retained when reversing the two
convolution factors. This is an exact change of integration variable. -/
theorem regularized_eq_kernel_convolution (ρ : Plane → ℝ) :
    regularized ρ =
      kernel ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).flip, volume] ρ := by
  exact (convolution_flip _).symm

theorem regularized_eq_integral_swap (ρ : Plane → ℝ) (x : Plane) :
    regularized ρ x = ∫ y : Plane, ρ (x - y) • kernel y :=
  convolution_eq_swap _

theorem integrable_integrand {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    Integrable (fun y : Plane => ρ y • kernel (x - y)) volume :=
  hc.convolutionExists_left (lsmul ℝ ℝ) hρ.continuous locallyIntegrable_kernel x

theorem integrable_integrand_swap {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    Integrable (fun y : Plane => ρ (x - y) • kernel y) volume :=
  (hc.convolutionExists_left (lsmul ℝ ℝ) hρ.continuous locallyIntegrable_kernel x).integrable_swap

theorem integrable_gradient_integrand {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    Integrable (fun y : Plane =>
      (lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Plane (fderiv ℝ ρ y)
        (kernel (x - y))) volume :=
  (hc.fderiv ℝ).convolutionExists_left _ (hρ.continuous_fderiv (by simp))
    locallyIntegrable_kernel x

theorem contDiff_regularized {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    ContDiff ℝ (⊤ : ℕ∞) (regularized ρ) :=
  hc.contDiff_convolution_left _ hρ locallyIntegrable_kernel

theorem hasFDerivAt_regularized {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    HasFDerivAt (regularized ρ) (gradient ρ x) x :=
  hc.hasFDerivAt_convolution_left _ (hρ.of_le (by simp)) locallyIntegrable_kernel x

theorem continuous_gradient {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) : Continuous (gradient ρ) := by
  have heq : gradient ρ = fderiv ℝ (regularized ρ) :=
    funext fun x => (hasFDerivAt_regularized hρ hc x).fderiv.symm
  rw [heq]
  exact (contDiff_regularized hρ hc).continuous_fderiv (by simp)

/-- The actual finite L¹/L∞ near/far bound; its applications below prove
membership before taking the real norms. -/
def scalarBound (ψ : Plane → ℝ) : ℝ :=
  2 * Real.pi * (eLpNorm ψ ⊤ volume).toReal + (eLpNorm ψ 1 volume).toReal

theorem scalarBound_nonneg (ψ : Plane → ℝ) : 0 ≤ scalarBound ψ := by
  unfold scalarBound
  positivity

theorem norm_regularized_le {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    ‖regularized ρ x‖ ≤ scalarBound ρ :=
  norm_canonicalVelocity_le_one_top
    (hρ.continuous.memLp_of_hasCompactSupport hc)
    (hρ.continuous.memLp_of_hasCompactSupport hc) x

def directionalKernel (ρ : Plane → ℝ) (e : Plane) : Plane → ℝ :=
  fun y => fderiv ℝ ρ y e

theorem continuous_directionalKernel {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (e : Plane) : Continuous (directionalKernel ρ e) :=
  (hρ.continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasCompactSupport_directionalKernel {ρ : Plane → ℝ}
    (hc : HasCompactSupport ρ) (e : Plane) : HasCompactSupport (directionalKernel ρ e) :=
  (hc.fderiv ℝ).comp_left (g := fun ell : Plane →L[ℝ] ℝ => ell e) rfl

/-- Evaluating the genuine operator integral gives an actual canonical
velocity of a derivative of ρ, with no differentiation of the singular K. -/
theorem gradient_apply_eq_canonicalVelocity {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x e : Plane) :
    gradient ρ x e = canonicalVelocity (directionalKernel ρ e) x := by
  change (∫ y : Plane,
    (lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Plane (fderiv ℝ ρ y)
      (kernel (x - y))) e = _
  rw [ContinuousLinearMap.integral_apply (integrable_gradient_integrand hρ hc x)]
  rfl

theorem norm_gradient_apply_le {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x e : Plane) :
    ‖gradient ρ x e‖ ≤ scalarBound (directionalKernel ρ e) := by
  rw [gradient_apply_eq_canonicalVelocity hρ hc]
  exact norm_canonicalVelocity_le_one_top
    ((continuous_directionalKernel hρ e).memLp_of_hasCompactSupport
      (hasCompactSupport_directionalKernel hc e))
    ((continuous_directionalKernel hρ e).memLp_of_hasCompactSupport
      (hasCompactSupport_directionalKernel hc e)) x

def derivativeBound (ρ : Plane → ℝ) : ℝ :=
  scalarBound (directionalKernel ρ 1) + scalarBound (directionalKernel ρ Complex.I)

theorem derivativeBound_nonneg (ρ : Plane → ℝ) : 0 ≤ derivativeBound ρ :=
  add_nonneg (scalarBound_nonneg _) (scalarBound_nonneg _)

/-- Bounds on the two actual real coordinate derivatives give a uniform
bound on the full real operator norm. -/
theorem norm_gradient_le {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    ‖gradient ρ x‖ ≤ derivativeBound ρ := by
  apply opNorm_le_bound _ (derivativeBound_nonneg ρ)
  intro z
  rw [JacobianArea.apply_real_basis]
  calc
    _ ≤ ‖z.re‖ * ‖gradient ρ x 1‖ + ‖z.im‖ * ‖gradient ρ x Complex.I‖ := by
      simpa only [norm_smul] using norm_add_le (z.re • gradient ρ x 1) (z.im • gradient ρ x Complex.I)
    _ ≤ ‖z‖ * scalarBound (directionalKernel ρ 1) +
        ‖z‖ * scalarBound (directionalKernel ρ Complex.I) := by
      gcongr
      · exact Complex.abs_re_le_norm z
      · exact norm_gradient_apply_le hρ hc x 1
      · exact Complex.abs_im_le_norm z
      · exact norm_gradient_apply_le hρ hc x Complex.I
    _ = derivativeBound ρ * ‖z‖ := by unfold derivativeBound; ring

/-- Trace passes through a genuinely integrable operator-valued convolution. -/
theorem trace_gradient_eq_integral {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    LinearMap.trace ℝ Plane (gradient ρ x).toLinearMap =
      ∫ y : Plane, fderiv ℝ ρ y (kernel (x - y)) := by
  rw [← VelocityMollification.traceMap_eq]
  change VelocityMollification.traceMap (∫ y : Plane,
    (lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Plane (fderiv ℝ ρ y)
      (kernel (x - y))) = _
  rw [← VelocityMollification.traceMap.integral_comp_comm (integrable_gradient_integrand hρ hc x)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [VelocityMollification.traceMap_eq, VelocityMollification.trace_derivative_integrand]

/-- The full weak divergence identity of K includes its singular origin.
Testing it with z↦ρ(x−z) gives the actual zero trace of the regularized field. -/
theorem trace_gradient_eq_zero {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    LinearMap.trace ℝ Plane (gradient ρ x).toLinearMap = 0 := by
  let ψ : Plane → ℝ := fun z => ρ (x - z)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hρ.comp (contDiff_const.sub contDiff_id)
  have hcψ : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hdψ (z : Plane) : fderiv ℝ ψ z = -(fderiv ℝ ρ (x - z)) := by
    have hd : HasFDerivAt ψ
        ((fderiv ℝ ρ (x - z)).comp (0 - ContinuousLinearMap.id ℝ Plane)) z :=
      (hρ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp z
        ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))
    convert hd.fderiv using 1
    ext w
    simp
  have htest := (kernel_distributionally_divergenceFree hψ hcψ).2
  simp_rw [hdψ, neg_apply] at htest
  rw [integral_neg, neg_eq_zero] at htest
  rw [trace_gradient_eq_integral hρ hc x]
  calc
    (∫ y : Plane, fderiv ℝ ρ y (kernel (x - y))) =
        ∫ z : Plane, fderiv ℝ ρ (x - z) (kernel z) := by
      simpa only [sub_sub_self] using
        (integral_sub_left_eq_self (fun y : Plane => fderiv ℝ ρ y (kernel (x - y))) volume x).symm
    _ = 0 := htest

theorem isC1FieldOn {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (a b : ℝ) :
    IsC1FieldOn (fun _ => regularized ρ) (fun _ => gradient ρ) a b
      (Real.toNNReal (derivativeBound ρ)) := by
  refine ⟨((contDiff_regularized hρ hc).continuous.comp continuous_snd).continuousOn,
    ((continuous_gradient hρ hc).comp continuous_snd).continuousOn,
    fun _ _ x => hasFDerivAt_regularized hρ hc x, ?_⟩
  intro _ _ x
  simpa only [Real.coe_toNNReal _ (derivativeBound_nonneg ρ)] using norm_gradient_le hρ hc x

theorem isInvertibleRegularLagrangianFlow {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    Flow.IsInvertibleRegularLagrangianFlow (fun _ => regularized ρ)
      (SmoothRegularFlow.forward (fun _ => regularized ρ))
      (SmoothRegularFlow.inverse (fun _ => regularized ρ)) := by
  exact SmoothRegularFlow.isInvertibleRegularLagrangianFlow (isC1FieldOn hρ hc 0 1)
    (fun _ _ x => trace_gradient_eq_zero hρ hc x)

def kernelSequence (n : ℕ) : Plane → Plane := regularized (MollifierApproximation.mollifier n)

def gradientSequence (n : ℕ) : Plane → Plane →L[ℝ] Plane :=
  gradient (MollifierApproximation.mollifier n)

theorem kernelSequence_eq_canonicalVelocity (n : ℕ) :
    kernelSequence n = canonicalVelocity (MollifierApproximation.mollifier n) := rfl

theorem contDiff_kernelSequence (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (kernelSequence n) :=
  contDiff_regularized (MollifierApproximation.contDiff_mollifier n)
    (MollifierApproximation.hasCompactSupport_mollifier n)

theorem norm_kernelSequence_le (n : ℕ) (x : Plane) :
    ‖kernelSequence n x‖ ≤ scalarBound (MollifierApproximation.mollifier n) :=
  norm_regularized_le (MollifierApproximation.contDiff_mollifier n)
    (MollifierApproximation.hasCompactSupport_mollifier n) x

theorem norm_gradientSequence_le (n : ℕ) (x : Plane) :
    ‖gradientSequence n x‖ ≤ derivativeBound (MollifierApproximation.mollifier n) :=
  norm_gradient_le (MollifierApproximation.contDiff_mollifier n)
    (MollifierApproximation.hasCompactSupport_mollifier n) x

theorem trace_gradientSequence_eq_zero (n : ℕ) (x : Plane) :
    LinearMap.trace ℝ Plane (gradientSequence n x).toLinearMap = 0 :=
  trace_gradient_eq_zero (MollifierApproximation.contDiff_mollifier n)
    (MollifierApproximation.hasCompactSupport_mollifier n) x

theorem sequence_isC1FieldOn (n : ℕ) (a b : ℝ) :
    IsC1FieldOn (fun _ => kernelSequence n) (fun _ => gradientSequence n) a b
      (Real.toNNReal (derivativeBound (MollifierApproximation.mollifier n))) :=
  isC1FieldOn (MollifierApproximation.contDiff_mollifier n)
    (MollifierApproximation.hasCompactSupport_mollifier n) a b

theorem sequence_isInvertibleRegularLagrangianFlow (n : ℕ) :
    Flow.IsInvertibleRegularLagrangianFlow (fun _ => kernelSequence n)
      (SmoothRegularFlow.forward (fun _ => kernelSequence n))
      (SmoothRegularFlow.inverse (fun _ => kernelSequence n)) :=
  isInvertibleRegularLagrangianFlow (MollifierApproximation.contDiff_mollifier n)
    (MollifierApproximation.hasCompactSupport_mollifier n)

end EulerLean.Euler.RegularizedKernel
