import EulerLean.Patch.RadialAreaCentroid

/-!
# Genuine zero planar measure of a continuous bounded radial boundary

The boundary is literally norm(y)=R(arg(y)). Its actual measurable
indicator has a genuine finite compact carrier before polar change of
variables. The nonnegative polar norm transformation proves absolute
integrability of the radial-angular density BEFORE product Fubini.
At each angle only the single radius R(theta) is exceptional, a genuine
Lebesgue null set. Thus the original indicator integral is zero; its
proved integrability and nonnegativity imply the original boundary is
null. No pointwise-a.e. limit, boundary-null, Jordan, transport or C1
profile hypothesis is supplied. This is a source82 radial-density path
prerequisite; no PDE or flow conclusion is asserted. No private proof
is imported or adapted.
-/

noncomputable section
namespace EulerLean.Patch.RadialBoundaryNull
open Set Filter MeasureTheory Euler
open scoped ENNReal

def boundary (R:ℝ→ℝ):Set Plane:={y | ‖y‖=R (Complex.arg y)}

theorem measurableSet_boundary {R:ℝ→ℝ} (hR:Continuous R):MeasurableSet (boundary R):=
  measurableSet_eq_fun measurable_norm (hR.measurable.comp Complex.measurable_arg)

theorem volume_boundary {R:ℝ→ℝ} (hR:Continuous R) {B:ℝ} (hB:∀θ,R θ≤B):
    (volume:Measure Plane) (boundary R)=0:=by
  have hS:=measurableSet_boundary hR
  have hSB:boundary R⊆Metric.closedBall (0:Plane) B:=by
    intro y hy
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hy.le.trans (hB _)
  let F:Plane→ℝ:=(boundary R).indicator (fun _=>1)
  have hFm:Measurable F:=measurable_const.indicator hS
  have hI:Integrable F volume:=((continuous_const:Continuous (fun _:Plane=>(1:ℝ))).continuousOn.integrableOn_compact
    (isCompact_closedBall (0:Plane) B)).mono_set hSB |>.integrable_indicator hS
  have hp:=polar_integrable_of_measurable_integrable hFm hI
  have hz:(∫y,F y)=0:=by
    rw [←Complex.integral_comp_polarCoord_symm F]
    simp only [polarCoord_target,polarCoord_symm_eq_kernelCircle,smul_eq_mul]
    rw [Measure.volume_eq_prod] at hp ⊢
    rw [←setIntegral_prod_swap (Ioi (0:ℝ)) (Ioo (-Real.pi) Real.pi)]
    have hps:IntegrableOn (fun p:ℝ×ℝ=>p.2*F (kernelCircle p.2 p.1))
        (Ioo (-Real.pi) Real.pi ×ˢ Ioi (0:ℝ)) (volume.prod volume):=by
      simpa only [Function.comp_def,Prod.swap] using hp.swap
    simp only [Prod.swap]
    rw [setIntegral_prod _ hps]
    have he:(fun θ:ℝ=>∫r in Ioi (0:ℝ),r*F (kernelCircle r θ))=ᵐ[(volume:Measure ℝ).restrict (Ioo (-Real.pi) Real.pi)]0:=by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hn:∀ᵐr∂(volume:Measure ℝ),r∉({R θ}:Set ℝ):=
        measure_eq_zero_iff_ae_notMem.mp (by simp)
      have hg:(fun r:ℝ=>r*F (kernelCircle r θ))=ᵐ[(volume:Measure ℝ).restrict (Ioi (0:ℝ))]0:=by
        filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae hn] with r hr hne
        have hr0:0<r:=hr
        have hnot:kernelCircle r θ∉boundary R:=by
          simpa only [boundary,mem_ofPred_eq,norm_kernelCircle_eq_abs,abs_of_pos hr0,
            RadialDomain.arg_kernelCircle hr0 hθ,mem_singleton_iff] using hne
        simp only [F,indicator_of_notMem hnot,mul_zero,Pi.zero_apply]
      simpa only [Pi.zero_apply,integral_zero] using integral_congr_ae hg
    rw [integral_congr_ae he]
    simp only [Pi.zero_apply,integral_zero]
  have hAE:F=ᵐ[volume]0:=(integral_eq_zero_iff_of_nonneg (fun y=>by
    exact indicator_nonneg (fun _ _=>zero_le_one) _) hI).mp hz
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hAE] with y hy
  intro hmem
  have hfalse:(1:ℝ)=0:=by simpa only [F,indicator_of_mem hmem,Pi.zero_apply] using hy
  exact one_ne_zero hfalse

end EulerLean.Patch.RadialBoundaryNull
