import EulerLean.Euler.SmoothRegularFlow
import EulerLean.Euler.JointDriftSpatialDivergence
import EulerLean.Euler.JointDriftSmoothing
import Mathlib.Analysis.Calculus.MeanValue

/-! Same-kernel global derivative/Lipschitz bound, auxiliary to the genuine
smooth-flow constructor cited by source Lemma6.4, printed65–66. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.JointDriftKernelLipschitz
open Set Filter MeasureTheory ContinuousLinearMap JointDriftSmoothing
open scoped ENNReal NNReal Topology Convolution

private theorem rank_one_bound (ell : Spacetime →L[ℝ] ℝ) (v : Plane) {U : ℝ}
    (hU : 0 ≤ U) (hv : ‖v‖ ≤ U) :
    ‖(lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Spacetime ell v‖ ≤ ‖ell‖ * U := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) hU)
  intro w
  change ‖(ell w) • v‖ ≤ (‖ell‖ * U) * ‖w‖
  rw [norm_smul]
  calc
    _ ≤ (‖ell‖ * ‖w‖) * U :=
      mul_le_mul (ell.le_opNorm w) hv (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

private theorem derivative_kernel_bound {u : ℝ → Plane → Plane} {U : ℝ}
    (hU : 0 ≤ U)
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hspeed : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume),
      ‖u z.1 z.2‖ ≤ U) :
    ∀ n : ℕ,
      Integrable (fun y : Spacetime => ‖fderiv ℝ (JointDriftSmoothing.kernel n) y‖) volume ∧
      0 ≤ U * (∫ y : Spacetime, ‖fderiv ℝ (JointDriftSmoothing.kernel n) y‖) ∧
      (∀ z : Spacetime, ‖fderiv ℝ (smoothed u n) z‖ ≤
        U * (∫ y : Spacetime, ‖fderiv ℝ (JointDriftSmoothing.kernel n) y‖)) ∧
      LipschitzWith (Real.toNNReal
        (U * (∫ y : Spacetime, ‖fderiv ℝ (JointDriftSmoothing.kernel n) y‖))) (smoothed u n) := by
  have hData := zeroExtend_data hU hu hspeed
  have hSmooth := JointDriftSmoothing.joint_smoothing hU hu hspeed
  intro n
  have hKernel := hSmooth.2.1 n
  have hDcont := hKernel.1.continuous_fderiv (by simp)
  have hDI : Integrable (fun y : Spacetime =>
      ‖fderiv ℝ (JointDriftSmoothing.kernel n) y‖) volume :=
    hDcont.norm.integrable_of_hasCompactSupport (hKernel.2.1.fderiv ℝ).norm
  have hC : 0 ≤ U * (∫ y : Spacetime, ‖fderiv ℝ (JointDriftSmoothing.kernel n) y‖) :=
    mul_nonneg hU (integral_nonneg fun _ => norm_nonneg _)
  have hBound (z : Spacetime) : ‖fderiv ℝ (smoothed u n) z‖ ≤
      U * (∫ y : Spacetime, ‖fderiv ℝ (JointDriftSmoothing.kernel n) y‖) := by
    let J : Spacetime → (Spacetime →L[ℝ] Plane) := fun y =>
      (lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Spacetime
        (fderiv ℝ (JointDriftSmoothing.kernel n) y) (zeroExtend u (z - y))
    have hI : Integrable J volume :=
      (hKernel.2.1.fderiv ℝ).convolutionExists_left
        (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        ((lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Spacetime)
        hDcont (hData.1.locallyIntegrable le_top) z
    have hFull : HasFDerivAt (smoothed u n) (∫ y : Spacetime, J y) z :=
      hKernel.2.1.hasFDerivAt_convolution_left
        (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (lsmul ℝ ℝ) (hKernel.1.of_le (by simp)) (hData.1.locallyIntegrable le_top) z
    have hSpeed : ∀ᵐ y ∂(volume : Measure Spacetime), ‖zeroExtend u (z - y)‖ ≤ U :=
      (((volume : Measure ℝ).prod (volume : Measure Plane)).measurePreserving_sub_left z).quasiMeasurePreserving.ae hData.2
    have hPoint : ∀ᵐ y ∂(volume : Measure Spacetime),
        ‖J y‖ ≤ ‖fderiv ℝ (JointDriftSmoothing.kernel n) y‖ * U := by
      filter_upwards [hSpeed] with y hy
      exact rank_one_bound (fderiv ℝ (JointDriftSmoothing.kernel n) y)
        (zeroExtend u (z - y)) hU hy
    rw [hFull.fderiv]
    calc
      _ ≤ ∫ y : Spacetime, ‖fderiv ℝ (JointDriftSmoothing.kernel n) y‖ * U :=
        norm_integral_le_of_norm_le (hDI.mul_const U) hPoint
      _ = _ := by rw [integral_mul_const, mul_comm]
  refine ⟨hDI, hC, hBound, ?_⟩
  apply lipschitzWith_of_nnnorm_fderiv_le
    (hKernel.2.2.2.2.2.2.1.differentiable (by simp))
  intro z
  have hb := hBound z
  rw [← Real.coe_toNNReal _ hC] at hb
  exact_mod_cast hb

end EulerLean.Euler.JointDriftKernelLipschitz

/-! Closed smooth whole-plane flow for the SAME joint smoothing, on the
physical unit interval. All analytic field data are internally derived. -/
namespace EulerLean.Euler.JointDriftSmoothFlow
open Set Filter MeasureTheory ContinuousLinearMap JointDriftSmoothing PDE.Analysis.ODE
open scoped ENNReal NNReal Topology Convolution

theorem smoothed_regular_flow {u : ℝ → Plane → Plane} {U : ℝ}
    (hU : 0 ≤ U)
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hspeed : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume),
      ‖u z.1 z.2‖ ≤ U)
    (hdiv : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        Integrable (fun z : Plane => fderiv ℝ ψ z (u t z)) volume ∧
          (∫ z : Plane, fderiv ℝ ψ z (u t z)) = 0) :
    ∀ n : ℕ,
      let K : ℝ≥0 := Real.toNNReal
        (U * (∫ y : Spacetime, ‖fderiv ℝ (JointDriftSmoothing.kernel n) y‖))
      let v : ℝ → Plane → Plane := fun t x => smoothed u n (t, x)
      let Dv : ℝ → Plane → Plane →L[ℝ] Plane := fun t x =>
        (fderiv ℝ (smoothed u n) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)
      Integrable (fun y : Spacetime => ‖fderiv ℝ (JointDriftSmoothing.kernel n) y‖) volume ∧
      0 ≤ U * (∫ y : Spacetime, ‖fderiv ℝ (JointDriftSmoothing.kernel n) y‖) ∧
      (∀ z : Spacetime, ‖fderiv ℝ (smoothed u n) z‖ ≤
        U * (∫ y : Spacetime, ‖fderiv ℝ (JointDriftSmoothing.kernel n) y‖)) ∧
      LipschitzWith K (smoothed u n) ∧
      IsC1FieldOn v Dv 0 1 K ∧
      Flow.IsInvertibleRegularLagrangianFlow v
        (SmoothRegularFlow.forward v) (SmoothRegularFlow.inverse v) ∧
      Continuous (fun p : Icc (0 : ℝ) 1 × Plane =>
        SmoothRegularFlow.inverse v p.1.1 p.2) ∧
      ∀ x : Plane, ContinuousOn (fun t : ℝ => SmoothRegularFlow.inverse v t x)
        (Icc (0 : ℝ) 1) := by
  have hNorm := JointDriftKernelLipschitz.derivative_kernel_bound hU hu hspeed
  have hSmooth := JointDriftSmoothing.joint_smoothing hU hu hspeed
  have hTrace := JointDriftSpatialDivergence.joint_spatial_trace_zero hU hu hspeed hdiv
  intro n
  let K : ℝ≥0 := Real.toNNReal
    (U * (∫ y : Spacetime, ‖fderiv ℝ (JointDriftSmoothing.kernel n) y‖))
  let v : ℝ → Plane → Plane := fun t x => smoothed u n (t, x)
  let Dv : ℝ → Plane → Plane →L[ℝ] Plane := fun t x =>
    (fderiv ℝ (smoothed u n) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)
  have hN := hNorm n
  have hC := (hSmooth.2.1 n).2.2.2.2.2.2.1
  have hDeriv (t : ℝ) (x : Plane) : HasFDerivAt (v t) (Dv t x) x :=
    (hC.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have hv : IsC1FieldOn v Dv 0 1 K := by
    refine ⟨hC.continuous.continuousOn, ?_, fun t _ x => hDeriv t x, ?_⟩
    · exact ((hC.continuous_fderiv (by simp)).clm_comp_const
        (ContinuousLinearMap.inr ℝ ℝ Plane)).continuousOn
    · intro t _ x
      change ‖(fderiv ℝ (smoothed u n) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)‖ ≤ _
      calc
        _ ≤ ‖fderiv ℝ (smoothed u n) (t, x)‖ * ‖ContinuousLinearMap.inr ℝ ℝ Plane‖ :=
          (fderiv ℝ (smoothed u n) (t, x)).opNorm_comp_le _
        _ ≤ ‖fderiv ℝ (smoothed u n) (t, x)‖ * 1 :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inr_le_one ℝ ℝ Plane) (norm_nonneg _)
        _ = ‖fderiv ℝ (smoothed u n) (t, x)‖ := mul_one _
        _ ≤ (K : ℝ) := by
          simpa only [K, Real.coe_toNNReal _ hN.2.1] using hN.2.2.1 (t, x)
  have ht : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      LinearMap.trace ℝ Plane (Dv t x).toLinearMap = 0 := by
    intro t _ x
    have h := hTrace n t x
    rw [(hDeriv t x).fderiv] at h
    exact h
  have hFlow := SmoothRegularFlow.isInvertibleRegularLagrangianFlow hv ht
  have hInv : Continuous (fun p : Icc (0 : ℝ) 1 × Plane =>
      SmoothRegularFlow.inverse v p.1.1 p.2) := by
    apply hv.isLipschitzFieldOn.continuousOn_flowOn.comp_continuous
      (continuous_const.prodMk
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    intro p
    exact ⟨by norm_num, p.1.property, mem_univ _⟩
  refine ⟨hN.1, hN.2.1, hN.2.2.1, hN.2.2.2, hv, hFlow, hInv, ?_⟩
  intro x
  apply hv.isLipschitzFieldOn.continuousOn_flowOn.comp
    (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
  intro t ht
  exact ⟨by norm_num, ht, mem_univ _⟩

end EulerLean.Euler.JointDriftSmoothFlow
