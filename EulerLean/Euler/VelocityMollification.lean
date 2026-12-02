import EulerLean.Euler.SmoothRegularFlow
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Spatial mollification of a genuinely bounded prescribed velocity

The convolution is the actual Bochner integral against a real compactly
supported smooth kernel. Its spatial derivative is the convolution with the
actual derivative of the kernel. Joint continuity and a global derivative
bound are proved before constructing a smooth flow. No normalization or
positivity of the kernel, nor convergence of an approximation, is asserted.
-/

noncomputable section

namespace EulerLean.Euler.VelocityMollification

open Set Filter MeasureTheory ContinuousLinearMap PDE.Analysis.ODE
open scoped Convolution NNReal Topology

def velocity (ρ : Plane → ℝ) (v : ℝ → Plane → Plane) (t : ℝ) : Plane → Plane :=
  ρ ⋆[lsmul ℝ ℝ, volume] v t

def derivative (ρ : Plane → ℝ) (v : ℝ → Plane → Plane) (t : ℝ) :
    Plane → Plane →L[ℝ] Plane :=
  fderiv ℝ ρ ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Plane, volume] v t

theorem velocity_eq_integral (ρ : Plane → ℝ) (v : ℝ → Plane → Plane) (t : ℝ) (x : Plane) :
    velocity ρ v t x = ∫ y : Plane, ρ y • v t (x - y) := rfl

theorem continuous_slice {v : ℝ → Plane → Plane} {a b t : ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b) :
    Continuous (v t) :=
  hv.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, mem_univ _⟩)

theorem integrable_velocity_integrand {ρ : Plane → ℝ} {v : ℝ → Plane → Plane} {a b t : ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b) (x : Plane) :
    Integrable (fun y : Plane => ρ y • v t (x - y)) volume :=
  hc.convolutionExists_left (lsmul ℝ ℝ) hρ.continuous (continuous_slice hv ht).locallyIntegrable x

theorem integrable_derivative_integrand {ρ : Plane → ℝ} {v : ℝ → Plane → Plane} {a b t : ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b) (x : Plane) :
    Integrable (fun y : Plane =>
      (lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Plane (fderiv ℝ ρ y)
        (v t (x - y))) volume :=
  (hc.fderiv ℝ).convolutionExists_left _ (hρ.continuous_fderiv (by simp))
    (continuous_slice hv ht).locallyIntegrable x

/-- Differentiating the actual convolution puts the derivative on the smooth
kernel; no spatial differentiability of the original velocity is assumed. -/
theorem hasFDerivAt_velocity {ρ : Plane → ℝ} {v : ℝ → Plane → Plane} {a b t : ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b) (x : Plane) :
    HasFDerivAt (velocity ρ v t) (derivative ρ v t x) x :=
  hc.hasFDerivAt_convolution_left _ (hρ.of_le (by simp))
    (continuous_slice hv ht).locallyIntegrable x

theorem contDiff_velocity {ρ : Plane → ℝ} {v : ℝ → Plane → Plane} {a b t : ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b) :
    ContDiff ℝ (⊤ : ℕ∞) (velocity ρ v t) :=
  hc.contDiff_convolution_left _ hρ (continuous_slice hv ht).locallyIntegrable

/-- Fixed integration variables and compact kernel support give actual joint
continuity, including the physical time endpoints. -/
theorem continuousOn_velocity {ρ : Plane → ℝ} {v : ℝ → Plane → Plane} {a b : ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) :
    ContinuousOn (Function.uncurry (velocity ρ v)) (Icc a b ×ˢ univ) := by
  have hcomp : ContinuousOn (fun q : (ℝ × Plane) × Plane => v q.1.1 (q.1.2 - q.2))
      ((Icc a b ×ˢ univ) ×ˢ univ) :=
    hv.comp (continuous_fst.fst.prodMk (continuous_fst.snd.sub continuous_snd)).continuousOn
      (fun q hq => ⟨hq.1.1, mem_univ _⟩)
  exact continuousOn_integral_of_compact_support hc.isCompact
    ((hρ.continuous.comp continuous_snd).continuousOn.smul hcomp)
    (fun p y _ hy => by simp [image_eq_zero_of_notMem_tsupport hy])

theorem continuousOn_derivative {ρ : Plane → ℝ} {v : ℝ → Plane → Plane} {a b : ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) :
    ContinuousOn (Function.uncurry (derivative ρ v)) (Icc a b ×ˢ univ) := by
  have hcomp : ContinuousOn (fun q : (ℝ × Plane) × Plane => v q.1.1 (q.1.2 - q.2))
      ((Icc a b ×ˢ univ) ×ˢ univ) :=
    hv.comp (continuous_fst.fst.prodMk (continuous_fst.snd.sub continuous_snd)).continuousOn
      (fun q hq => ⟨hq.1.1, mem_univ _⟩)
  have hD : Continuous (fun q : (ℝ × Plane) × Plane => fderiv ℝ ρ q.2) :=
    (hρ.continuous_fderiv (by simp)).comp continuous_snd
  exact continuousOn_integral_of_compact_support (hc.fderiv ℝ).isCompact
    ((((lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Plane).continuous.comp hD).continuousOn.clm_apply
      hcomp)
    (fun p y _ hy => by simp [image_eq_zero_of_notMem_tsupport hy])

theorem norm_derivative_integrand_le (ell : Plane →L[ℝ] ℝ) (z : Plane) :
    ‖(lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Plane ell z‖ ≤ ‖ell‖ * ‖z‖ := by
  apply opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  simp only [precompL_apply, lsmul_apply, norm_smul]
  calc
    ‖ell w‖ * ‖z‖ ≤ (‖ell‖ * ‖w‖) * ‖z‖ := by gcongr; exact ell.le_opNorm w
    _ = (‖ell‖ * ‖z‖) * ‖w‖ := by ring

theorem norm_velocity_le {ρ : Plane → ℝ} {v : ℝ → Plane → Plane} {a b U t : ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (hspeed : ∀ t ∈ Icc a b, ∀ x, ‖v t x‖ ≤ U) (ht : t ∈ Icc a b) (x : Plane) :
    ‖velocity ρ v t x‖ ≤ U * ∫ y : Plane, ‖ρ y‖ := by
  rw [velocity_eq_integral]
  calc
    _ ≤ ∫ y : Plane, ‖ρ y‖ * U := by
      apply norm_integral_le_of_norm_le
        ((hρ.continuous.integrable_of_hasCompactSupport hc).norm.mul_const U)
      exact Eventually.of_forall fun y => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hspeed t ht _) (norm_nonneg _)
    _ = _ := by rw [integral_mul_const]; ring

/-- The actual uniform spatial derivative bound is U times the finite L¹
norm of the derivative of the smooth kernel. -/
theorem norm_derivative_le {ρ : Plane → ℝ} {v : ℝ → Plane → Plane} {a b U t : ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (hspeed : ∀ t ∈ Icc a b, ∀ x, ‖v t x‖ ≤ U) (ht : t ∈ Icc a b) (x : Plane) :
    ‖derivative ρ v t x‖ ≤ U * ∫ y : Plane, ‖fderiv ℝ ρ y‖ := by
  change ‖∫ y : Plane,
    (lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Plane (fderiv ℝ ρ y)
      (v t (x - y))‖ ≤ _
  calc
    _ ≤ ∫ y : Plane, ‖fderiv ℝ ρ y‖ * U := by
      apply norm_integral_le_of_norm_le
        (((hρ.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hc.fderiv ℝ)).norm.mul_const U)
      exact Eventually.of_forall fun y => (norm_derivative_integrand_le _ _).trans
        (mul_le_mul_of_nonneg_left (hspeed t ht _) (norm_nonneg _))
    _ = _ := by rw [integral_mul_const]; ring

/-- An explicit nonnegative Lipschitz constant; under U≥0 its real value is
exactly the displayed derivative bound. -/
def derivativeBound (ρ : Plane → ℝ) (U : ℝ) : ℝ≥0 :=
  Real.toNNReal (U * ∫ y : Plane, ‖fderiv ℝ ρ y‖)

theorem isC1FieldOn {ρ : Plane → ℝ} {v : ℝ → Plane → Plane} {a b U : ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (hU : 0 ≤ U)
    (hspeed : ∀ t ∈ Icc a b, ∀ x, ‖v t x‖ ≤ U) :
    IsC1FieldOn (velocity ρ v) (derivative ρ v) a b (derivativeBound ρ U) := by
  refine ⟨continuousOn_velocity hρ hc hv, continuousOn_derivative hρ hc hv,
    fun t ht x => hasFDerivAt_velocity hρ hc hv ht x, ?_⟩
  intro t ht x
  simpa only [derivativeBound, Real.coe_toNNReal _ (mul_nonneg hU (integral_nonneg (fun y => norm_nonneg _)))]
    using norm_derivative_le hρ hc hspeed ht x

/-- The actual real planar trace as a continuous linear map, using the real
basis 1,i. This permits passing the trace through a genuine Bochner integral. -/
def traceMap : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.apply ℝ Plane (1 : Plane)) +
    Complex.imCLM.comp (ContinuousLinearMap.apply ℝ Plane Complex.I)

theorem traceMap_eq (T : Plane →L[ℝ] Plane) :
    traceMap T = LinearMap.trace ℝ Plane T.toLinearMap := by
  simp only [traceMap, add_apply, comp_apply, apply_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, JacobianArea.trace_coordinates]

theorem trace_derivative_integrand (ell : Plane →L[ℝ] ℝ) (z : Plane) :
    LinearMap.trace ℝ Plane
      ((lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Plane ell z).toLinearMap = ell z := by
  have heq :
      ((lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Plane ell z).toLinearMap =
        ell.toLinearMap.smulRight z := by
    ext w
    rfl
  rw [heq, LinearMap.trace_smulRight]
  rfl

theorem trace_derivative_eq_integral {ρ : Plane → ℝ} {v : ℝ → Plane → Plane} {a b t : ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b) (x : Plane) :
    LinearMap.trace ℝ Plane (derivative ρ v t x).toLinearMap =
      ∫ y : Plane, fderiv ℝ ρ y (v t (x - y)) := by
  rw [← traceMap_eq]
  change traceMap (∫ y : Plane,
    (lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Plane (fderiv ℝ ρ y)
      (v t (x - y))) = _
  rw [← traceMap.integral_comp_comm (integrable_derivative_integrand hρ hc hv ht x)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [traceMap_eq, trace_derivative_integrand]

/-- Actual spatial weak divergence, tested with the translated/reflected
kernel, forces the trace of the actual derivative convolution to vanish.
The tested identity includes genuine integrability, and the derivative
convolution is also integrable before passing its trace through the integral. -/
theorem trace_derivative_eq_zero {ρ : Plane → ℝ} {v : ℝ → Plane → Plane} {a b t : ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b)
    (hdiv : ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      Integrable (fun z : Plane => fderiv ℝ ψ z (v t z)) volume ∧
        (∫ z : Plane, fderiv ℝ ψ z (v t z)) = 0) (x : Plane) :
    LinearMap.trace ℝ Plane (derivative ρ v t x).toLinearMap = 0 := by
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
  have htest := (hdiv ψ hψ hcψ).2
  simp_rw [hdψ, neg_apply] at htest
  rw [integral_neg, neg_eq_zero] at htest
  rw [trace_derivative_eq_integral hρ hc hv ht x]
  calc
    (∫ y : Plane, fderiv ℝ ρ y (v t (x - y))) =
        ∫ z : Plane, fderiv ℝ ρ (x - z) (v t z) := by
      simpa only [sub_sub_self] using
        (integral_sub_left_eq_self (fun y : Plane => fderiv ℝ ρ y (v t (x - y))) volume x).symm
    _ = 0 := htest

/-- Apply the proved smooth-flow construction only after deriving the
spatial derivative, its uniform bound and its trace-zero identity. -/
theorem isInvertibleRegularLagrangianFlow {ρ : Plane → ℝ} {v : ℝ → Plane → Plane} {U : ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (hv : ContinuousOn (Function.uncurry v) (Icc (0 : ℝ) 1 ×ˢ univ)) (hU : 0 ≤ U)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖v t x‖ ≤ U)
    (hdiv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ψ : Plane → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      Integrable (fun z : Plane => fderiv ℝ ψ z (v t z)) volume ∧
        (∫ z : Plane, fderiv ℝ ψ z (v t z)) = 0) :
    Flow.IsInvertibleRegularLagrangianFlow (velocity ρ v)
      (SmoothRegularFlow.forward (velocity ρ v)) (SmoothRegularFlow.inverse (velocity ρ v)) := by
  apply SmoothRegularFlow.isInvertibleRegularLagrangianFlow (isC1FieldOn hρ hc hv hU hspeed)
  intro t ht x
  exact trace_derivative_eq_zero hρ hc hv ht (hdiv t ht) x

end EulerLean.Euler.VelocityMollification
