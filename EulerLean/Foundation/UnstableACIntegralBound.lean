import EulerLean.Foundation.IntegratedGronwall
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Genuine unstable scalar prefix integral from AC and a residual

For actual closed-interval AC u, a>=c>0 and |u'-a*u|<=F AE,
true |u| AC and its actual derivative yield
integral|u| <= (|u(end)|-|u(start)|+integral F)/c.
At zeros the true derivative of |u| vanishes by its local minimum.
Weighted integrability and AC FTC precede comparison. The terminal value
is retained; no future bound, crossing, sign or initial-zero assumption
is supplied. This generic calculus leaf is not a source/PDE producer.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.UnstableACIntegralBound
open Set Filter MeasureTheory
open scoped Topology

private theorem derivative_lower {u : ℝ → ℝ} {t v w a c E : ℝ}
    (hu : HasDerivAt u v t) (habs : HasDerivAt (fun s=>|u s|) w t)
    (hLower : c≤a) (hRate : |v-a*u t|≤E) : c*|u t|≤w+E := by
  by_cases hp : 0<u t
  · have hh : HasDerivAt (fun s=>|u s|) v t:=by
      simpa only [Function.comp_def,one_mul] using! (hasDerivAt_abs_pos hp).comp t hu
    have hw:=habs.unique hh
    rw [hw,abs_of_pos hp]
    have hmul:=mul_le_mul_of_nonneg_right hLower hp.le
    linarith only [hmul,(abs_le.mp hRate).1]
  · by_cases hn : u t<0
    · have hh : HasDerivAt (fun s=>|u s|) (-v) t:=by
        simpa only [Function.comp_def,neg_one_mul] using! (hasDerivAt_abs_neg hn).comp t hu
      have hw:=habs.unique hh
      rw [hw,abs_of_neg hn]
      have hmul:=mul_le_mul_of_nonneg_right hLower (neg_nonneg.mpr hn.le)
      nlinarith only [hmul,(abs_le.mp hRate).2]
    · have hz : u t=0:=le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
      have hmin : IsLocalMin (fun s=>|u s|) t:=
        Eventually.of_forall (fun s=>by simpa only [hz,abs_zero] using abs_nonneg (u s))
      have hw:=hmin.hasDerivAt_eq_zero habs
      rw [hz,abs_zero,mul_zero,hw,zero_add]
      exact (abs_nonneg _).trans hRate

/-- An actual L1 residual and positive expansion give every closed prefix integral. -/
theorem prefix_bound {u a F : ℝ → ℝ} {S c : ℝ} (hS : 0≤S)
    (hu : AbsolutelyContinuousOnInterval u 0 S) (hc : 0<c)
    (hF : Integrable F ((volume:Measure ℝ).restrict (Icc 0 S)))
    (hRate : ∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 S)), |deriv u t-a t*u t|≤F t)
    (hLower : ∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 S)), c≤a t) :
    Integrable (fun t=>|u t|) ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      ∀ σ∈Icc (0:ℝ) S, (∫ t in 0..σ,|u t|)≤(|u σ|-|u 0|+(∫ t in 0..σ,F t))/c := by
  have hAbs : AbsolutelyContinuousOnInterval (fun t=>|u t|) 0 S:=by
    simpa only [Real.norm_eq_abs] using
      IntegratedGronwall.absolutelyContinuous_comp_lipschitzOn (A:=Set.univ) hu
        lipschitzWith_one_norm.lipschitzOnWith (fun _ _=>mem_univ _)
  have hAbsI : Integrable (fun t=>|u t|) ((volume:Measure ℝ).restrict (Icc 0 S)):=
    hAbs.continuousOn.mono Icc_subset_uIcc |>.integrableOn_compact isCompact_Icc
  have hD : ∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 S)),
      c*|u t|≤deriv (fun z=>|u z|) t+F t:=by
    filter_upwards [hu.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      hAbs.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),hRate,hLower,
      ae_restrict_mem measurableSet_Ioo] with t hut hat hrt hlt ht
    have htm : t∈uIcc (0:ℝ) S:=Icc_subset_uIcc (Ioo_subset_Icc_self ht)
    exact derivative_lower (hut htm).hasDerivAt (hat htm).hasDerivAt hlt hrt
  have hDC : ∀ᵐ t ∂((volume:Measure ℝ).restrict (Icc 0 S)),
      c*|u t|≤deriv (fun z=>|u z|) t+F t:=by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hD
  have hII:= (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hAbsI
  have hFI:= (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hF
  refine ⟨hAbsI,?_⟩
  intro σ hσ
  have hSub : uIcc (0:ℝ) σ⊆uIcc (0:ℝ) S:=by
    simpa only [uIcc_of_le hσ.1,uIcc_of_le hS] using Icc_subset_Icc le_rfl hσ.2
  have hCmp:=intervalIntegral.integral_mono_ae_restrict hσ.1 ((hII.mono_set hSub).const_mul c)
    (((hAbs.mono hSub).intervalIntegrable_deriv).add (hFI.mono_set hSub))
    (hDC.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl hσ.2) le_rfl)))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (hAbs.mono hSub).intervalIntegrable_deriv (hFI.mono_set hSub),
    (hAbs.mono hSub).integral_deriv_eq_sub] at hCmp
  apply (le_div_iff₀ hc).mpr
  simpa only [mul_comm] using hCmp

/-- Constant residual corollary; the terminal value remains actual. -/
theorem constant_bound {u a : ℝ → ℝ} {S c E : ℝ} (hS : 0≤S)
    (hu : AbsolutelyContinuousOnInterval u 0 S) (hc : 0<c)
    (hRate : ∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 S)), |deriv u t-a t*u t|≤E)
    (hLower : ∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 S)), c≤a t) :
    Integrable (fun t=>|u t|) ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      ∀ σ∈Icc (0:ℝ) S, (∫ t in 0..σ,|u t|)≤(|u σ|-|u 0|+E*σ)/c := by
  have hh:=prefix_bound hS hu hc (integrable_const E) hRate hLower
  refine ⟨hh.1,?_⟩
  intro σ hσ
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm σ E] using hh.2 σ hσ

end EulerLean.UnstableACIntegralBound
