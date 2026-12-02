import EulerLean.Foundation.Plane
import EulerLean.Foundation.IntegratedGronwall
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Genuine logarithmic separation calculus for AC trajectories

Source PDF p.66, before (6.9). The actual distance of two AC trajectories
is AC by the norm's Lipschitz bound. The positive logarithmic composition
is AC on its actual compact range. Its actual a.e. derivative is bounded
using the genuine trajectory jets. Collisions are handled by the local
minimum of the distance, rather than differentiating the norm at zero.

The ODE wrapper separates the velocity difference at the second path and
uses an actual spatial pointwise estimate at BOTH path points. True L1
costs and scalar AC FTC then give the integrated logarithmic bound on all
closed endpoints with the same initial position. The spatial estimate and
path-cost integrability are intermediate analytic inputs; their flow/MP
derivation, inverse-flow compactness and the canonical application are
separate. No logarithmic derivative or integral inequality is assumed.
-/

noncomputable section
namespace EulerLean.LogDistanceAC

open Set Filter MeasureTheory
open scoped Topology NNReal

def separation (δ : ℝ) (X Y : ℝ → Plane) (t : ℝ) : ℝ :=
  Real.log (1 + ‖X t - Y t‖ / δ)

theorem absolutelyContinuous_norm {Z : ℝ → Plane} {a b : ℝ}
    (hZ : AbsolutelyContinuousOnInterval Z a b) :
    AbsolutelyContinuousOnInterval (fun t => ‖Z t‖) a b :=
  IntegratedGronwall.absolutelyContinuous_comp_lipschitzOn
    (A := Set.univ) hZ lipschitzWith_one_norm.lipschitzOnWith (fun _ _ => mem_univ _)

theorem absolutelyContinuous_separation {X Y : ℝ → Plane} {a b δ : ℝ}
    (hδ : 0 < δ) (hX : AbsolutelyContinuousOnInterval X a b)
    (hY : AbsolutelyContinuousOnInterval Y a b) :
    AbsolutelyContinuousOnInterval (separation δ X Y) a b := by
  have hn := absolutelyContinuous_norm (hX.sub hY)
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hn.continuousOn
  have hl : ContDiffOn ℝ 1 (fun r : ℝ => Real.log (1 + r / δ)) (Icc 0 M) := by
    apply (contDiffOn_const.add (contDiffOn_id.div_const δ)).log
    intro r hr
    exact (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hr.1 hδ.le)).ne'
  obtain ⟨L, hL⟩ := hl.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  apply IntegratedGronwall.absolutelyContinuous_comp_lipschitzOn hn hL
  intro t ht
  exact ⟨norm_nonneg _, by simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_norm] using hM t ht⟩

/-- The norm's actual scalar derivative has the correct bound, including at zero. -/
theorem norm_derivative_le {Z : ℝ → Plane} {V : Plane} {t d : ℝ}
    (hZ : HasDerivAt Z V t) (hn : HasDerivAt (fun s => ‖Z s‖) d t) : d ≤ ‖V‖ := by
  by_cases hz : Z t = 0
  · have hmin : IsLocalMin (fun s => ‖Z s‖) t :=
      Eventually.of_forall fun s => by simpa only [hz, norm_zero] using norm_nonneg (Z s)
    rw [hmin.hasDerivAt_eq_zero hn]
    exact norm_nonneg _
  · have hp : 0 < ‖Z t‖ := norm_pos_iff.mpr hz
    have he := hZ.norm_sq.unique (hn.pow 2)
    have hi := real_inner_le_norm (Z t) V
    have he' : 2 * inner ℝ (Z t) V = 2 * ‖Z t‖ * d := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using he
    nlinarith

/-- The exact positive-denominator logarithmic chain rule and norm derivative bound. -/
theorem deriv_separation_le {X Y : ℝ → Plane} {VX VY : Plane} {t d δ : ℝ}
    (hδ : 0 < δ) (hX : HasDerivAt X VX t) (hY : HasDerivAt Y VY t)
    (hn : HasDerivAt (fun s => ‖X s - Y s‖) d t) :
    deriv (separation δ X Y) t ≤ ‖VX - VY‖ / (δ + ‖X t - Y t‖) := by
  have hp : 0 < 1 + ‖X t - Y t‖ / δ := by positivity
  have hd : HasDerivAt (separation δ X Y) (d / (δ + ‖X t - Y t‖)) t := by
    have heq : d / (δ + ‖X t - Y t‖) = (d / δ) / (1 + ‖X t - Y t‖ / δ) := by
      field_simp
    rw [heq]
    exact ((hn.div_const δ).const_add 1).log hp.ne'
  rw [hd.deriv]
  exact div_le_div_of_nonneg_right (norm_derivative_le (hX.sub hY) hn) (by positivity)

/-- Genuine AE trajectory jets imply the logarithmic differential estimate. -/
theorem ae_deriv_separation_le {X Y : ℝ → Plane} {u v : ℝ → Plane → Plane}
    {G : ℝ → Plane → ℝ} {a b δ C : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hX : AbsolutelyContinuousOnInterval X a b) (hY : AbsolutelyContinuousOnInterval Y a b)
    (hode : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      HasDerivAt X (u t (X t)) t ∧ HasDerivAt Y (v t (Y t)) t)
    (hG : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)), 0 ≤ G t (X t) + G t (Y t))
    (hspace : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖u t (X t) - u t (Y t)‖ ≤ C * ‖X t - Y t‖ * (G t (X t) + G t (Y t))) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      deriv (separation δ X Y) t ≤ C * (G t (X t) + G t (Y t)) +
        δ⁻¹ * ‖u t (Y t) - v t (Y t)‖ := by
  have hn := absolutelyContinuous_norm (hX.sub hY)
  filter_upwards [hn.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
    hode, hG, hspace, ae_restrict_mem measurableSet_Ioo] with t ht ho hg hs htm
  have hnt := (ht (by simpa only [uIcc_of_le hab] using Ioo_subset_Icc_self htm)).hasDerivAt
  apply (deriv_separation_le hδ ho.1 ho.2 hnt).trans
  have hD : 0 ≤ ‖X t - Y t‖ := norm_nonneg _
  have hE : 0 ≤ ‖u t (Y t) - v t (Y t)‖ := norm_nonneg _
  have hden : 0 < δ + ‖X t - Y t‖ := by positivity
  have hA : 0 ≤ C * (G t (X t) + G t (Y t)) := mul_nonneg hC hg
  have hv : ‖u t (X t) - v t (Y t)‖ ≤
      C * ‖X t - Y t‖ * (G t (X t) + G t (Y t)) + ‖u t (Y t) - v t (Y t)‖ := by
    calc
      _ ≤ ‖u t (X t) - u t (Y t)‖ + ‖u t (Y t) - v t (Y t)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add hs le_rfl
  apply (div_le_div_of_nonneg_right hv hden.le).trans
  apply (div_le_iff₀ hden).mpr
  have hid : δ⁻¹ * δ = 1 := inv_mul_cancel₀ hδ.ne'
  have hpos : 0 ≤ δ⁻¹ * ‖u t (Y t) - v t (Y t)‖ * ‖X t - Y t‖ := by positivity
  nlinarith [mul_nonneg hA hδ.le]

/-- All closed endpoints, with genuine L1 costs and the same actual initial position. -/
theorem separation_le_integral {X Y : ℝ → Plane} {u v : ℝ → Plane → Plane}
    {G : ℝ → Plane → ℝ} {a b δ C : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hX : AbsolutelyContinuousOnInterval X a b) (hY : AbsolutelyContinuousOnInterval Y a b)
    (hinit : X a = Y a)
    (hode : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      HasDerivAt X (u t (X t)) t ∧ HasDerivAt Y (v t (Y t)) t)
    (hG : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)), 0 ≤ G t (X t) + G t (Y t))
    (hspace : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖u t (X t) - u t (Y t)‖ ≤ C * ‖X t - Y t‖ * (G t (X t) + G t (Y t)))
    (hGI : Integrable (fun t => G t (X t) + G t (Y t)) ((volume : Measure ℝ).restrict (Icc a b)))
    (hEI : Integrable (fun t => ‖u t (Y t) - v t (Y t)‖) ((volume : Measure ℝ).restrict (Icc a b))) :
    AbsolutelyContinuousOnInterval (separation δ X Y) a b ∧
      ∀ t ∈ Icc a b, separation δ X Y t ≤
        C * (∫ s in a..t, G s (X s) + G s (Y s)) +
          δ⁻¹ * (∫ s in a..t, ‖u s (Y s) - v s (Y s)‖) := by
  have hac := absolutelyContinuous_separation hδ hX hY
  have hd := ae_deriv_separation_le hab hδ hC hX hY hode hG hspace
  have hd' : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc a b)),
      deriv (separation δ X Y) t ≤ C * (G t (X t) + G t (Y t)) +
        δ⁻¹ * ‖u t (Y t) - v t (Y t)‖ := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hcost : IntervalIntegrable (fun t => C * (G t (X t) + G t (Y t)) +
      δ⁻¹ * ‖u t (Y t) - v t (Y t)‖) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((hGI.const_mul C).add (hEI.const_mul δ⁻¹))
  refine ⟨hac, fun t ht => ?_⟩
  have hsub : uIcc a t ⊆ uIcc a b := by
    simpa only [uIcc_of_le ht.1, uIcc_of_le hab] using Icc_subset_Icc le_rfl ht.2
  have hb := intervalIntegral.integral_mono_ae_restrict ht.1
    (hac.mono hsub).intervalIntegrable_deriv (hcost.mono_set hsub)
    (hd'.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl)))
  rw [(hac.mono hsub).integral_deriv_eq_sub] at hb
  have hzero : separation δ X Y a = 0 := by simp only [separation, hinit, sub_self, norm_zero, zero_div, add_zero, Real.log_one]
  rw [hzero, sub_zero, intervalIntegral.integral_add
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hGI).const_mul C |>.mono_set hsub)
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hEI).const_mul δ⁻¹ |>.mono_set hsub),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hb
  exact hb

end EulerLean.LogDistanceAC
