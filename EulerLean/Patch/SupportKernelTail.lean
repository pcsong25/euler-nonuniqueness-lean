import EulerLean.Euler.CanonicalLogLipschitz

/-!
# Actual singular-kernel interpolation for support estimates

Source: PDF page 79, the singular tail integral preceding (7.9).
The physical kernel includes its actual zero value at the origin.
Every singular row is genuinely absolutely integrable before splitting.
The exact near coefficient 2 pi and the actual mass/r far bound are
optimized at a true positive square-root radius. Zero height and zero
mass reduce to the actual zero density almost everywhere.
No support maximum, characteristic ODE or radius-growth law is assumed.
-/

noncomputable section
namespace EulerLean.Patch.SupportKernelTail

open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

def kernelIntegral (f : Plane → ℝ) (y : Plane) : ℝ := ∫ z : Plane, ‖kernel (y - z)‖ * f z

theorem integrable_kernelDensity {f : Plane → ℝ}
    (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume)
    (hpos : ∀ᵐ z ∂(volume : Measure Plane), 0 ≤ f z) (y : Plane) :
    Integrable (fun z : Plane => ‖kernel (y - z)‖ * f z) volume := by
  have hi := (integrable_vorticity_smul_kernel_of_memLp_one_top h1 hTop y).norm
  apply hi.congr
  filter_upwards [hpos] with z hz
  simp only [norm_smul, Real.norm_of_nonneg hz, mul_comm]

/-- Actual near/far scalar estimate for EVERY positive splitting radius. -/
theorem kernelIntegral_le_near_far {f : Plane → ℝ} {M r : ℝ}
    (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume)
    (hpos : ∀ᵐ z ∂(volume : Measure Plane), 0 ≤ f z)
    (hheight : ∀ᵐ z ∂(volume : Measure Plane), f z ≤ M) (hr : 0 < r) (y : Plane) :
    kernelIntegral f y ≤ 2 * Real.pi * M * r + (∫ z : Plane, f z) / r := by
  let S := Metric.ball y r
  have hS : MeasurableSet S := Metric.isOpen_ball.measurableSet
  have hi := integrable_kernelDensity h1 hTop hpos y
  have hf := memLp_one_iff_integrable.mp h1
  have hnear : (∫ z in S, ‖kernel (y - z)‖ * f z) ≤ 2 * Real.pi * M * r := by
    have hK := integral_norm_kernel_sub_ball y hr
    calc
      _ ≤ ∫ z in S, M * ‖kernel (y - z)‖ := by
        apply integral_mono_ae hi.integrableOn (hK.1.const_mul M)
        filter_upwards [hheight.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
        exact (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_eq (mul_comm _ _)
      _ = _ := by rw [integral_const_mul, hK.2]; ring
  have hfar : (∫ z in Sᶜ, ‖kernel (y - z)‖ * f z) ≤ (∫ z : Plane, f z) / r := by
    calc
      _ ≤ ∫ z in Sᶜ, r⁻¹ * f z := by
        apply integral_mono_ae hi.integrableOn (hf.integrableOn.const_mul _)
        filter_upwards [hpos.filter_mono (ae_mono Measure.restrict_le_self),
          ae_restrict_mem hS.compl] with z hz hzs
        have hdist : r ≤ ‖y - z‖ := by
          have hd : r ≤ dist z y := le_of_not_gt hzs
          simpa only [dist_eq_norm, norm_sub_rev] using hd
        have hK : ‖kernel (y - z)‖ ≤ r⁻¹ := by
          rw [norm_kernel]
          simpa only [one_div] using one_div_le_one_div_of_le hr hdist
        exact mul_le_mul_of_nonneg_right hK hz
      _ = r⁻¹ * ∫ z in Sᶜ, f z := integral_const_mul _ _
      _ ≤ r⁻¹ * ∫ z : Plane, f z := mul_le_mul_of_nonneg_left
        (integral_mono_measure Measure.restrict_le_self hpos hf) (inv_pos.mpr hr).le
      _ = _ := by ring
  unfold kernelIntegral
  rw [← integral_add_compl hS hi]
  exact add_le_add hnear hfar

/-- Sharp mass/height scaling of the ACTUAL singular row. This includes
zero mass or height through genuine AE-zero-density arguments. -/
theorem kernelIntegral_le_sqrt_mass_height {f : Plane → ℝ} {M : ℝ}
    (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume)
    (hpos : ∀ᵐ z ∂(volume : Measure Plane), 0 ≤ f z) (hM : 0 ≤ M)
    (hheight : ∀ᵐ z ∂(volume : Measure Plane), f z ≤ M) (y : Plane) :
    kernelIntegral f y ≤ (2 * Real.pi + 1) * Real.sqrt (M * ∫ z : Plane, f z) := by
  have hf := memLp_one_iff_integrable.mp h1
  by_cases hfzero : f =ᵐ[volume] 0
  · have hm : (∫ z : Plane, f z) = 0 := (integral_congr_ae hfzero).trans (by simp)
    have hk : kernelIntegral f y = 0 := by
      unfold kernelIntegral
      calc
        _ = ∫ z : Plane, (0 : ℝ) := integral_congr_ae (hfzero.mono fun z hz => by simp only [hz, Pi.zero_apply, mul_zero])
        _ = 0 := by simp
    simp only [hk, hm, mul_zero, Real.sqrt_zero, le_refl]
  have hMpos : 0 < M := by
    by_contra h
    apply hfzero
    filter_upwards [hpos, hheight] with z hz hh
    exact le_antisymm (hh.trans (le_of_not_gt h)) hz
  have hmpos : 0 < ∫ z : Plane, f z := by
    by_contra h
    have hm : (∫ z : Plane, f z) = 0 := le_antisymm (le_of_not_gt h) (integral_nonneg_of_ae hpos)
    exact hfzero ((integral_eq_zero_iff_of_nonneg_ae hpos hf).mp hm)
  let a := Real.sqrt M
  let b := Real.sqrt (∫ z : Plane, f z)
  have ha : 0 < a := Real.sqrt_pos.mpr hMpos
  have hb : 0 < b := Real.sqrt_pos.mpr hmpos
  have hsa : a ^ 2 = M := Real.sq_sqrt hM
  have hsb : b ^ 2 = ∫ z : Plane, f z := Real.sq_sqrt hmpos.le
  have hbal1 : M * (b / a) = a * b := by
    rw [← mul_div_assoc]
    apply (div_eq_iff ha.ne').mpr
    nlinarith [congrArg (fun v : ℝ => v * b) hsa]
  have hbal2 : (∫ z : Plane, f z) / (b / a) = a * b := by
    rw [div_div_eq_mul_div]
    apply (div_eq_iff hb.ne').mpr
    nlinarith [congrArg (fun v : ℝ => a * v) hsb]
  calc
    _ ≤ 2 * Real.pi * M * (b / a) + (∫ z : Plane, f z) / (b / a) :=
      kernelIntegral_le_near_far h1 hTop hpos hheight (div_pos hb ha) y
    _ = (2 * Real.pi) * (M * (b / a)) + (∫ z : Plane, f z) / (b / a) := by ring
    _ = (2 * Real.pi + 1) * (a * b) := by rw [hbal1, hbal2]; ring
    _ = _ := by rw [Real.sqrt_mul hM]

end EulerLean.Patch.SupportKernelTail
