import EulerLean.Euler.CanonicalContinuity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Genuine local L2 comparison from finite Lq norms

Source PDF65, the Holder restriction step before (6.7). The finite-measure
exponent comparison is first proved in ENNReal, including actual local L2
membership. The whole right side is finite before converting to a real norm.
Only a finite observation set is used; no global velocity L2 is assumed.
-/

noncomputable section
namespace EulerLean.Euler.LocalLpComparison
open MeasureTheory Set
open scoped ENNReal

def factor (q : ℝ) (s : Set Plane) : ℝ := (volume s).toReal ^ ((1/2 : ℝ)-1/q)

theorem factor_nonneg (q : ℝ) (s : Set Plane) : 0 ≤ factor q s :=
  Real.rpow_nonneg ENNReal.toReal_nonneg _

theorem memLp_and_norm_two_restrict_le {E : Type*} [NormedAddCommGroup E]
    {q : ℝ} (hq : 2 ≤ q) {f : Plane → E}
    (hf : MemLp f (ENNReal.ofReal q) volume) (s : Set Plane) (hs : volume s ≠ ⊤) :
    MemLp f 2 (volume.restrict s) ∧
      (eLpNorm f 2 (volume.restrict s)).toReal ≤ factor q s *
        (eLpNorm f (ENNReal.ofReal q) volume).toReal := by
  have hqpos : 0 < q := by linarith
  have hq2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hs
  have hm := (hf.restrict s).mono_exponent hq2
  have hraw := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq2 (hf.aestronglyMeasurable.restrict (s := s))
  have hexp : 0 ≤ (1/2 : ℝ)-1/q :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hq)
  have hraw' : eLpNorm f 2 (volume.restrict s) ≤
      eLpNorm f (ENNReal.ofReal q) volume * volume s ^ ((1/2 : ℝ)-1/q) := by
    apply hraw.trans
    simp only [ENNReal.toReal_ofNat,ENNReal.toReal_ofReal hqpos.le,Measure.restrict_apply_univ]
    exact mul_le_mul_left (eLpNorm_mono_measure f Measure.restrict_le_self) _
  have hfinite : eLpNorm f (ENNReal.ofReal q) volume * volume s ^ ((1/2 : ℝ)-1/q) ≠ ⊤ :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg hexp hs)
  have hb := ENNReal.toReal_mono hfinite hraw'
  refine ⟨hm,?_⟩
  simpa only [ENNReal.toReal_mul,← ENNReal.toReal_rpow,factor,mul_comm] using hb

end EulerLean.Euler.LocalLpComparison
