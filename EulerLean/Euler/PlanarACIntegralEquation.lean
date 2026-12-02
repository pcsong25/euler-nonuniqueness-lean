import EulerLean.Euler.FlowSupport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Actual AC trajectory FTC and derivatives of integral equations

The real AC fundamental theorem gives every closed-time scalar identity from
actual a.e. derivative jets, with genuine rate integrability derived from AC.
Applying the real coordinate CLMs and commuting them with the TRUE integrable
Bochner interval integral proves the physical planar vector FTC. No vector
integral or trajectory derivative is assigned as a conclusion-defining field.

Conversely a genuinely integrable Banach-valued rate and an actual every-time
integral equation yield the true a.e. derivative through primary interval FTC
and neighborhood equality, without asserting endpoint differentiability.
Absolute continuity of a limiting physical trajectory will be supplied by its
already proved common Lipschitz bound, not assumed through this converse.
-/

noncomputable section
namespace EulerLean.Euler.PlanarACIntegralEquation
open Set Filter MeasureTheory
open scoped Topology

theorem scalar_eq_integral {a b:ℝ} (hab:a≤b) {f g:ℝ→ℝ}
    (hf:AbsolutelyContinuousOnInterval f a b)
    (hd:∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo a b)),HasDerivAt f (g t) t) :
    ∀t∈Icc a b,f t=f a+∫s in a..t,g s := by
  intro t ht
  have hsub:uIcc a t⊆uIcc a b := by
    simpa only [uIcc_of_le hab,uIcc_of_le ht.1] using Icc_subset_Icc le_rfl ht.2
  have hfac:=hf.mono hsub
  have hder:deriv f=ᵐ[(volume:Measure ℝ).restrict (Ioo a t)] g := by
    filter_upwards [hd.filter_mono (ae_mono
      (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2) le_rfl))] with s hs
    exact hs.deriv
  have hI:Integrable g ((volume:Measure ℝ).restrict (Ioo a t)) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp hfac.intervalIntegrable_deriv).congr hder
  have he:(∫s in a..t,g s)=f t-f a := by
    calc
      _ = ∫s in a..t,deriv f s := by
        simp only [intervalIntegral.integral_of_le ht.1,integral_Ioc_eq_integral_Ioo]
        exact integral_congr_ae hder.symm
      _ = _ := hfac.integral_deriv_eq_sub
  exact (sub_eq_iff_eq_add.mp he.symm).trans (add_comm _ _)

theorem eq_integral {a b:ℝ} (hab:a≤b) {f g:ℝ→Plane}
    (hf:AbsolutelyContinuousOnInterval f a b)
    (hg:Integrable g ((volume:Measure ℝ).restrict (Icc a b)))
    (hd:∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo a b)),HasDerivAt f (g t) t) :
    ∀t∈Icc a b,f t=f a+∫s in a..t,g s := by
  intro t ht
  have hsmall:IntervalIntegrable g volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hg.mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl))
  have hL (L:Plane→L[ℝ]ℝ) : L (f t)=L (f a)+L (∫s in a..t,g s) := by
    have hdL:∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo a b)),
        HasDerivAt (fun s↦L (f s)) (L (g s)) s :=
      hd.mono (fun s hs↦L.hasFDerivAt.comp_hasDerivAt s hs)
    have he := scalar_eq_integral hab (Flow.absolutelyContinuousOnInterval_continuousLinearMap hf L)
      hdL t ht
    rw [L.intervalIntegral_comp_comm hsmall] at he
    exact he
  apply Complex.ext
  · simpa only [Complex.add_re,Complex.reCLM_apply] using hL Complex.reCLM
  · simpa only [Complex.add_im,Complex.imCLM_apply] using hL Complex.imCLM

theorem ae_hasDerivAt_of_eq_integral {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b:ℝ} (hab:a≤b) {f g:ℝ→E}
    (hg:Integrable g ((volume:Measure ℝ).restrict (Icc a b)))
    (he:∀t∈Icc a b,f t=f a+∫s in a..t,g s) :
    ∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo a b)),HasDerivAt f (g t) t := by
  have hgi:IntervalIntegrable g volume a b := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg
  have ha:a∈uIcc a b := by simp
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    hgi.ae_hasDerivAt_integral.filter_mono (ae_mono Measure.restrict_le_self)] with t ht hp
  have ht':t∈uIcc a b := by simpa only [uIcc_of_le hab] using Ioo_subset_Icc_self ht
  apply ((hp ht' a ha).const_add (f a)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact he s hs

end EulerLean.Euler.PlanarACIntegralEquation
