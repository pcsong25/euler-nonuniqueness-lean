import EulerLean.Foundation.WeakL2LpBounds
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Genuine time-uniform slice bounds of a weak spacetime L2 limit

Source PDF65, vorticity bounds in Lemma6.3. Every original slice has an
actual raw Lp bound. Tonelli on EACH measurable time set gives an actual
localized spacetime seminorm bound. The proved closed convex Lp balls
preserve that bound under weak L2 convergence. Raising to the genuine
positive exponent and Tonelli recover the integral bound on EACH time set.
PRIMARY identification by all restricted nonnegative integrals then gives
the ORIGINAL limiting class a.e.-time slice bound, with the SAME constant.

No time-uniform limit bound, pointwise subsequence, slice convergence or
reflexivity certificate is assumed. Genuine finite bound and actual joint
strong measurability are used before concluding slice Lp membership.
The measure-equality wrapper preserves the original quotient measure and
requires its genuine product presentation. Actual Euler specialization is
separate; this does not construct a continuous limiting vorticity path.
-/

noncomputable section
namespace EulerLean.WeakLpTimeSlices
open Set Filter MeasureTheory Measure
open scoped ENNReal Topology NNReal

theorem slice_bound {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SigmaFinite μ] [SFinite ν]
    {p : ℝ≥0} (hp : 1≤p) {C : ℝ≥0∞}
    {f : ℕ → Lp ℝ 2 (μ.prod ν)} {w : Lp ℝ 2 (μ.prod ν)}
    (hbound : ∀ n, ∀ᵐ t ∂μ, eLpNorm (fun x => f n (t,x)) p ν≤C)
    (hweak : ∀ g, Tendsto (fun n => inner ℝ (f n) g) atTop (𝓝 (inner ℝ w g))) :
    ∀ᵐ t ∂μ, eLpNorm (fun x => w (t,x)) p ν≤C := by
  have hp0 : p≠0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hpr : (0:ℝ)<p := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hp)
  have hpe : (1:ℝ≥0∞)≤p := by exact_mod_cast hp
  let G : A → ℝ≥0∞ := fun t => ∫⁻ x, ‖w (t,x)‖ₑ^(p:ℝ) ∂ν
  have hGm : Measurable G := ((Lp.stronglyMeasurable w).measurable.enorm.pow_const (p:ℝ)).lintegral_prod_right
  have hGI : G≤ᵐ[μ] fun _ => C^(p:ℝ) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hGm
    intro s hs _hsfin
    let κ : Measure (A×B) := (μ.restrict s).prod ν
    have hκ : κ≤μ.prod ν := Measure.prod_mono Measure.restrict_le_self le_rfl
    have hn (n : ℕ) : (∫⁻ z, ‖f n z‖ₑ^(p:ℝ) ∂κ)≤C^(p:ℝ)*μ s := by
      rw [lintegral_prod _ (((Lp.stronglyMeasurable (f n)).measurable.enorm.pow_const (p:ℝ)).aemeasurable)]
      calc
        _ ≤ ∫⁻ _t, C^(p:ℝ) ∂μ.restrict s := by
          apply lintegral_mono_ae
          filter_upwards [(hbound n).filter_mono (ae_mono Measure.restrict_le_self)] with t ht
          rw [← eLpNorm_nnreal_pow_eq_lintegral hp0]
          exact ENNReal.rpow_le_rpow ht hpr.le
        _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]
    have hN (n : ℕ) : eLpNorm (f n) p κ≤(C^(p:ℝ)*μ s)^(1/(p:ℝ)) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by exact_mod_cast hp0) ENNReal.coe_ne_top,
        ENNReal.coe_toReal]
      exact ENNReal.rpow_le_rpow (hn n) (by positivity)
    have hw := WeakL2LpBounds.bound_of_weak_inner hκ hpe hN hweak
    have hwPow := ENNReal.rpow_le_rpow hw hpr.le
    rw [← ENNReal.rpow_mul,one_div,inv_mul_cancel₀ hpr.ne',ENNReal.rpow_one,
      eLpNorm_nnreal_pow_eq_lintegral hp0] at hwPow
    rw [lintegral_prod _ (((Lp.stronglyMeasurable w).measurable.enorm.pow_const (p:ℝ)).aemeasurable)] at hwPow
    simpa only [G,lintegral_const,Measure.restrict_apply_univ] using hwPow
  filter_upwards [hGI] with t ht
  dsimp only [G] at ht
  rw [← eLpNorm_nnreal_pow_eq_lintegral hp0] at ht
  exact (ENNReal.rpow_le_rpow_iff hpr).mp ht

theorem memLp_slices_of_measure_eq {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SigmaFinite μ] [SFinite ν]
    {κ : Measure (A×B)} (hκ : κ=μ.prod ν)
    {p : ℝ≥0} (hp : 1≤p) {C : ℝ≥0∞} (hC : C<⊤)
    {f : ℕ → Lp ℝ 2 κ} {w : Lp ℝ 2 κ}
    (hbound : ∀ n, ∀ᵐ t ∂μ, eLpNorm (fun x => f n (t,x)) p ν≤C)
    (hweak : ∀ g, Tendsto (fun n => inner ℝ (f n) g) atTop (𝓝 (inner ℝ w g))) :
    ∀ᵐ t ∂μ, MemLp (fun x => w (t,x)) p ν ∧ eLpNorm (fun x => w (t,x)) p ν≤C := by
  subst κ
  filter_upwards [slice_bound hp hbound hweak] with t ht
  have hm : StronglyMeasurable (fun x => w (t,x)) :=
    (Lp.stronglyMeasurable w).comp_measurable (measurable_const.prodMk measurable_id)
  exact ⟨⟨hm.aestronglyMeasurable,ht.trans_lt hC⟩,ht⟩

end EulerLean.WeakLpTimeSlices
