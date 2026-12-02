import EulerLean.Foundation.Plane
import EulerLean.Euler.TimeAveragedLp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Genuine finite-Lq translation bounds from the actual smooth derivative

Source: the Sobolev spatial approximation ingredient before (6.7), PDF p.65.
The actual C1 segment chain rule and FTC identify each pointwise increment.
Translation preserves planar Lebesgue measure; evaluation of the true Jacobian
has the actual bound norm(h) times its operator norm. Genuine joint continuity
and integral Minkowski prove membership and the translation estimate.

No Lq membership of the FIELD itself is assumed. In particular, the argument
does not introduce a whole-plane velocity L2 hypothesis.
-/

noncomputable section
namespace EulerLean.Euler.SmoothTranslationLp

open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem segment_integral_eq_sub {f : Plane → Plane} (hf : ContDiff ℝ 1 f) (x h : Plane) :
    (∫ t in (0 : ℝ)..1, fderiv ℝ f (x + t • h) h) = f (x + h) - f x := by
  have hγ (t : ℝ) : HasDerivAt (fun r : ℝ => x + r • h) h t := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const h).const_add x
  have hd (t : ℝ) : HasDerivAt (fun r : ℝ => f (x + r • h))
      (fderiv ℝ f (x + t • h) h) t :=
    ((hf.differentiable (by norm_num)) (x + t • h)).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hc : Continuous (fun t : ℝ => fderiv ℝ f (x + t • h) h) :=
    ((hf.continuous_fderiv (by norm_num)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hi : IntervalIntegrable (fun t : ℝ => fderiv ℝ f (x + t • h) h) volume 0 1 :=
    hc.intervalIntegrable (0 : ℝ) 1
  simpa only [zero_smul, one_smul, add_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi

theorem translated_evaluation_memLp_and_bound {J : Plane → Plane →L[ℝ] Plane}
    {p : ℝ≥0∞} (hJ : MemLp J p volume) (a h : Plane) :
    MemLp (fun x => J (x + a) h) p volume ∧
      (eLpNorm (fun x => J (x + a) h) p volume).toReal ≤ ‖h‖ * (eLpNorm J p volume).toReal := by
  have hm := measurePreserving_add_right (volume : Measure Plane) a
  have htranslate := hJ.comp_measurePreserving hm
  have hmem := htranslate.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ Plane h)
  have hb : eLpNorm (fun x => J (x + a) h) p volume ≤
      ENNReal.ofReal ‖h‖ * eLpNorm (fun x => J (x + a)) p volume := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ p
    exact Eventually.of_forall fun x => by
      simpa only [mul_comm] using (J (x + a)).le_opNorm h
  have heq : eLpNorm (fun x => J (x + a)) p volume = eLpNorm J p volume :=
    eLpNorm_comp_measurePreserving hJ.aestronglyMeasurable hm
  rw [heq] at hb
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ.eLpNorm_ne_top) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg h)] at hreal
  exact ⟨hmem, hreal⟩

/-- The actual increment is in Lq even though f itself need not be in Lq. -/
theorem translation_memLp_and_bound {f : Plane → Plane} (hf : ContDiff ℝ 1 f)
    {q : ℝ} (hq : 1 ≤ q) (hDf : MemLp (fderiv ℝ f) (ENNReal.ofReal q) volume) (h : Plane) :
    MemLp (fun x => f (x + h) - f x) (ENNReal.ofReal q) volume ∧
      (eLpNorm (fun x => f (x + h) - f x) (ENNReal.ofReal q) volume).toReal ≤
        ‖h‖ * (eLpNorm (fderiv ℝ f) (ENNReal.ofReal q) volume).toReal := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let F : ℝ → Plane → Plane := fun t x => fderiv ℝ f (x + t • h) h
  have hparam : Continuous (fun p : ℝ × Plane => p.2 + p.1 • h) := by fun_prop
  have hj : AEStronglyMeasurable (Function.uncurry F) (μ.prod volume) :=
    (((hf.continuous_fderiv (by norm_num)).comp hparam).clm_apply continuous_const).aestronglyMeasurable
  have hsections : ∀ᵐ t ∂μ, MemLp (F t) (ENNReal.ofReal q) volume ∧
      (eLpNorm (F t) (ENNReal.ofReal q) volume).toReal ≤
        ‖h‖ * (eLpNorm (fderiv ℝ f) (ENNReal.ofReal q) volume).toReal :=
    Eventually.of_forall fun t => translated_evaluation_memLp_and_bound hDf (t • h) h
  have hh : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const 1
  have hM : 0 ≤ ‖h‖ * (eLpNorm (fderiv ℝ f) (ENNReal.ofReal q) volume).toReal :=
    mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
  have havg := TimeAveragedLp.weighted_average_memLp hq hj hh hM hsections
  have heq (x : Plane) : (∫ t, (1 : ℝ) • F t x ∂μ) = f (x + h) - f x := by
    simp only [one_smul]
    rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    exact segment_integral_eq_sub hf x h
  have hcost : (∫ t, ‖(1 : ℝ)‖ ∂μ) = 1 := by norm_num [μ]
  refine ⟨havg.2.1.ae_eq (Eventually.of_forall heq), ?_⟩
  rw [← eLpNorm_congr_ae (Eventually.of_forall heq)]
  simpa only [hcost, one_mul] using havg.2.2

end EulerLean.Euler.SmoothTranslationLp
