import EulerLean.Foundation.KernelIntegrability
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Genuine far-kernel Lsigma membership for EVERY real sigma>2.
The actual two-dimensional radial exponent is 1-sigma<-1. The unit sphere
is removed only by its proved Haar-null measure. The proof uses primary
radial/improper-integral APIs and the owned fixed-six exterior proof as a
pattern; it copies/imports no private-library proof. K=x-perp/|x|^2 unchanged.
This is only kernel integrability, not a vorticity/pressure/path theorem.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.KernelFarIntegrability
open MeasureTheory Set Filter
open scoped ENNReal

theorem memLp_kernel_far {σ : ℝ} (hσ : 2<σ) :
    MemLp ((Metric.ball (0:Plane) 1)ᶜ.indicator kernel) (ENNReal.ofReal σ)
      (volume:Measure Plane) := by
  have hσ0:0<σ:=lt_trans (by norm_num) hσ
  let far:Plane→Plane:=(Metric.ball (0:Plane) 1)ᶜ.indicator kernel
  let f:ℝ→ℝ:=(Ioi (1:ℝ)).indicator (fun r=>r^(-σ))
  have hRadEq:(fun r:ℝ=>r*f r)=(Ioi (1:ℝ)).indicator (fun r=>r^(1-σ)):=by
    funext r
    by_cases hr:1<r
    · simp only [f,indicator_of_mem (show r∈Ioi (1:ℝ) from hr)]
      rw [show 1-σ=1+(-σ) by ring,Real.rpow_add (zero_lt_one.trans hr),Real.rpow_one]
    · simp only [f,indicator_of_notMem (show r∉Ioi (1:ℝ) from hr),mul_zero]
  have hRad:Integrable (fun r:ℝ=>r*f r) volume:=by
    rw [hRadEq]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith : 1-σ< -1)
      (by norm_num : (0:ℝ)<1)).integrable_indicator measurableSet_Ioi
  have hPlane:Integrable (fun x:Plane=>f ‖x‖) volume:=by
    apply (integrable_fun_norm_addHaar (volume:Measure Plane)).mpr
    simpa only [Complex.finrank_real_complex,Nat.reduceSub,pow_one,smul_eq_mul]
      using hRad.integrableOn
  have hSphere:∀ᵐ x:Plane ∂(volume:Measure Plane),x∉Metric.sphere 0 1:=
    measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere (volume:Measure Plane) 0 1)
  have hEq:(fun x:Plane=>‖far x‖^σ)=ᵐ[volume] fun x:Plane=>f ‖x‖:=by
    filter_upwards [hSphere] with x hx
    by_cases hlt:‖x‖<1
    · have hBall:x∈Metric.ball (0:Plane) 1:=by
        simpa only [Metric.mem_ball,dist_zero_right] using hlt
      simp [far,hBall,f,not_lt.mpr hlt.le,hσ0.ne']
    · have hne:‖x‖≠1:=fun h=>hx (by simpa only [Metric.mem_sphere,dist_zero_right] using h)
      have hgt:1<‖x‖:=lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
      have hBall:x∉Metric.ball (0:Plane) 1:=by
        simpa only [Metric.mem_ball,dist_zero_right] using hlt
      simp only [far,indicator_of_mem (show x∈(Metric.ball (0:Plane) 1)ᶜ from hBall),
        norm_kernel,f,indicator_of_mem (show ‖x‖∈Ioi (1:ℝ) from hgt)]
      exact (Real.rpow_neg_eq_inv_rpow ‖x‖ σ).symm
  have hm:AEStronglyMeasurable far (volume:Measure Plane):=
    (measurable_kernel.indicator Metric.isOpen_ball.measurableSet.compl).aestronglyMeasurable
  apply (integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hσ0).ne' ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_ofReal hσ0.le] using hPlane.congr hEq.symm

end EulerLean.KernelFarIntegrability
