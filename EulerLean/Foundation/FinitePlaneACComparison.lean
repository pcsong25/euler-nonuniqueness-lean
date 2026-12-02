import EulerLean.Foundation.FinitePlaneACIntegralEquation
import EulerLean.Foundation.ContinuousIntegratedGronwall

/-!
# Genuine AC comparison for finite planar trajectories

Source PDF pp.60--61, Lemma5.8 trajectory comparison. Actual component
AC and true AE jets derive rate L1 and the ORIGINAL configuration FTC
before integral norm estimates. The continuous maximum norm is never
differentiated. The primary scalar integral Gronwall then gives the
conservative exponential bound with genuinely integrable forcing.
No FTC, rate integrability, comparison curve, root or crossing is assigned.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.FinitePlaneACComparison
open Set Filter MeasureTheory
open scoped Topology

theorem bound {ι : Type*} [Fintype ι] {T K : ℝ} (hT : 0≤T) (hK : 0≤K)
    {f g vf vg : ℝ→ι→Plane}
    (hf : ∀ i, AbsolutelyContinuousOnInterval (fun t => f t i) 0 T)
    (hg : ∀ i, AbsolutelyContinuousOnInterval (fun t => g t i) 0 T)
    (hdf : ∀ i, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt (fun s => f s i) (vf t i) t)
    (hdg : ∀ i, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt (fun s => g s i) (vg t i) t)
    {ρ : ℝ→ℝ} (hρ : IntervalIntegrable ρ volume 0 T)
    (hρ0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0≤ρ t)
    (hRate : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      ‖vf t-vg t‖≤K*‖f t-g t‖+ρ t) :
    ∀ t∈Icc (0 : ℝ) T,
      ‖f t-g t‖≤(‖f 0-g 0‖+∫ s in 0..t,ρ s)*Real.exp (K*t) := by
  have hFP := FinitePlaneACIntegralEquation.finite_properties hT hf hdf
  have hGP := FinitePlaneACIntegralEquation.finite_properties hT hg hdg
  have hFC : ContinuousOn f (Icc (0 : ℝ) T) :=
    continuousOn_pi.mpr (fun i => (hf i).continuousOn.mono Icc_subset_uIcc)
  have hGC : ContinuousOn g (Icc (0 : ℝ) T) :=
    continuousOn_pi.mpr (fun i => (hg i).continuousOn.mono Icc_subset_uIcc)
  have hD : ContinuousOn (fun t => ‖f t-g t‖) (Icc (0 : ℝ) T) := (hFC.sub hGC).norm
  have hDI : IntervalIntegrable (fun t => ‖f t-g t‖) volume 0 T := hD.intervalIntegrable_of_Icc hT
  have hDom : IntervalIntegrable (fun t => K*‖f t-g t‖+ρ t) volume 0 T := (hDI.const_mul K).add hρ
  have hRateC : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),
      ‖vf t-vg t‖≤K*‖f t-g t‖+ρ t := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hRate
  have hSmall {v : ℝ→ι→Plane}
      (hv : Integrable v ((volume : Measure ℝ).restrict (Icc 0 T)))
      {t : ℝ} (ht : t∈Icc (0 : ℝ) T) : IntervalIntegrable v volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hv.mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl))
  have hIntegral (t : ℝ) (ht : t∈Icc (0 : ℝ) T) :
      ‖f t-g t‖≤‖f 0-g 0‖+∫ s in 0..t,K*‖f s-g s‖+ρ s := by
    have hFi := hSmall hFP.1 ht
    have hGi := hSmall hGP.1 ht
    have hDiff := hFi.sub hGi
    have hEq : f t-g t=(f 0-g 0)+∫ s in 0..t,vf s-vg s := by
      rw [hFP.2 t ht,hGP.2 t ht,intervalIntegral.integral_sub hFi hGi]
      exact add_sub_add_comm _ _ _ _
    have hDomSmall : IntervalIntegrable (fun s => K*‖f s-g s‖+ρ s) volume 0 t := hDom.mono_set (by
      simpa only [uIcc_of_le hT,uIcc_of_le ht.1] using Icc_subset_Icc le_rfl ht.2)
    have hCompare := intervalIntegral.integral_mono_ae_restrict ht.1 hDiff.norm hDomSmall
      (hRateC.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl)))
    calc
      _≤‖f 0-g 0‖+‖∫ s in 0..t,vf s-vg s‖ := by rw [hEq];exact norm_add_le _ _
      _≤‖f 0-g 0‖+∫ s in 0..t,‖vf s-vg s‖ :=
        add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht.1)
      _≤_ := add_le_add le_rfl hCompare
  exact ContinuousIntegratedGronwall.bound hT hK hD hρ hρ0 hIntegral

end EulerLean.FinitePlaneACComparison
