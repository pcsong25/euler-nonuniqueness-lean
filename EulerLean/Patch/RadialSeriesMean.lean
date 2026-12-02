/-
Genuine infinite coefficient-series integrals for source PDF85.
The literal density-weighted monomials are L1 and have an actual summable
pointwise majorant. Strong measurability of the summed field is proved
from its finite partial sums; the L1 majorant then proves integrability.
Only after these guards does dominated series integration identify the
actual integral with the series of C_n. A generic profile still gives an
integral, not a normalized probability mean. This is a static series
lemma, not a supplied Taylor expansion, centroid ODE or contour evolution.
-/
import EulerLean.Patch.RadialPolynomialMean
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace EulerLean.Patch.RadialSeriesMean
open Set MeasureTheory Filter RadialMonomialMean FourierRadialConstraints
open scoped Topology

theorem profile_lt_two {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hs : (∑' m,‖f m‖)<1) (θ : ℝ) : profile f θ<2 := by
  have hn := FourierReconstruction.norm_apply_le hf (θ:AddCircle (2*Real.pi))
  have hr := Complex.re_le_norm (FourierAngularDerivative.angular f θ)
  change 1+(FourierAngularDerivative.angular f θ).re<2
  change ‖FourierAngularDerivative.angular f θ‖≤_ at hn
  linarith

theorem norm_weighted_term_le {R : ℝ → ℝ} (hR : ∀ θ,R θ≤2)
    (c : ℕ → ℂ) (n : ℕ) (y : Plane) :
    ‖RadialAreaCentroid.density R y • (c n*(star y)^n)‖≤
      RadialAreaCentroid.density R y*((2:ℝ)^n*‖c n‖) := by
  by_cases hy : y∈RadialDomain.domain R
  · have hn : ‖y‖≤2 := hy.le.trans (hR (Complex.arg y))
    rw [norm_smul,Real.norm_of_nonneg (density_nonneg R y),norm_mul,norm_pow,norm_star]
    calc
      _ ≤ RadialAreaCentroid.density R y*(‖c n‖*(2:ℝ)^n) := by
        gcongr
        exact density_nonneg R y
      _ = _ := by ring
  · simp only [RadialAreaCentroid.density,indicator_of_notMem hy,zero_smul,norm_zero,zero_mul,le_refl]

theorem momentCoefficient_norm_le {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hr : ∀ m, f (-m)=star (f m)) (hs : (∑' m,‖f m‖)<1) (n : ℕ) :
    ‖momentCoefficient f n‖≤(∫ y:Plane,RadialAreaCentroid.density (profile f) y)*(2:ℝ)^n := by
  have hm := profile_monomial_integral hf hr hs n
  rw [← hm.2]
  have hμ := RadialAreaCentroid.integrable_density (continuous_profile f)
  calc
    _ ≤ ∫ y:Plane,‖RadialAreaCentroid.density (profile f) y • (star y)^n‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y:Plane,RadialAreaCentroid.density (profile f) y*(2:ℝ)^n := by
      apply integral_mono hm.1.norm (hμ.mul_const _)
      intro y
      simpa only [one_mul,norm_one,mul_one] using
        norm_weighted_term_le (fun θ => (profile_lt_two hf hs θ).le) (fun _ => 1) n y
    _ = _ := integral_mul_const _ _

theorem summable_moment_series {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hr : ∀ m, f (-m)=star (f m)) (hs : (∑' m,‖f m‖)<1)
    (c : ℕ → ℂ) (hc : Summable (fun n => (2:ℝ)^n*‖c n‖)) :
    Summable (fun n => ‖c n*momentCoefficient f n‖) := by
  apply (hc.mul_left (∫ y:Plane,RadialAreaCentroid.density (profile f) y)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro n
  rw [norm_mul]
  calc
    _ ≤ ‖c n‖*((∫ y:Plane,RadialAreaCentroid.density (profile f) y)*(2:ℝ)^n) :=
      mul_le_mul_of_nonneg_left (momentCoefficient_norm_le hf hr hs n) (norm_nonneg _)
    _ = _ := by ring

theorem profile_series_integral {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hr : ∀ m, f (-m)=star (f m)) (hs : (∑' m,‖f m‖)<1)
    (c : ℕ → ℂ) (hc : Summable (fun n => (2:ℝ)^n*‖c n‖)) :
    Integrable (fun y:Plane => ∑' n, RadialAreaCentroid.density (profile f) y •
      (c n*(star y)^n)) volume ∧
      HasSum (fun n => c n*momentCoefficient f n)
        (∫ y:Plane, ∑' n, RadialAreaCentroid.density (profile f) y • (c n*(star y)^n)) := by
  let μ := RadialAreaCentroid.density (profile f)
  let F : ℕ → Plane → ℂ := fun n y => μ y • (c n*(star y)^n)
  let B : ℕ → ℝ := fun n => (2:ℝ)^n*‖c n‖
  have hcs : Summable B := hc
  have he (n : ℕ) (y : Plane) : F n y=c n*(μ y • (star y)^n) := by
    simp only [F,Complex.real_smul]
    ring
  have hi (n : ℕ) : Integrable (F n) volume := by
    convert ((profile_monomial_integral hf hr hs n).1).const_mul (c n) using 1
    exact funext (he n)
  have hμ : Integrable μ volume := RadialAreaCentroid.integrable_density (continuous_profile f)
  have hb (n : ℕ) (y : Plane) : ‖F n y‖≤μ y*B n :=
    norm_weighted_term_le (fun θ => (profile_lt_two hf hs θ).le) c n y
  have hsn (y : Plane) : Summable (fun n => ‖F n y‖) :=
    (hc.mul_left (μ y)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hb n y)
  have hsum : AEStronglyMeasurable (fun y => ∑' n,F n y) volume := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (fun N => (integrable_finsetSum (Finset.range N) (fun n _ => hi n)).aestronglyMeasurable)
    exact Eventually.of_forall (fun y => ((hsn y).of_norm.hasSum.tendsto_sum_nat))
  have hbound (y : Plane) : ‖∑' n,F n y‖≤μ y*(∑' n,B n) := by
    calc
      _ ≤ ∑' n,‖F n y‖ := norm_tsum_le_tsum_norm (hsn y)
      _ ≤ ∑' n,μ y*B n := Summable.tsum_le_tsum (fun n => hb n y) (hsn y) (hc.mul_left (μ y))
      _ = _ := hc.tsum_mul_left (μ y)
  have hInt : Integrable (fun y => ∑' n,F n y) volume :=
    (hμ.mul_const (∑' n,B n)).mono' hsum (Eventually.of_forall hbound)
  have hdom : Integrable (fun y => ∑' n,μ y*B n) volume := by
    simpa only [hcs.tsum_mul_left] using hμ.mul_const (∑' n,B n)
  have hh := hasSum_integral_of_dominated_convergence (fun n y => μ y*B n)
    (fun n => (hi n).aestronglyMeasurable) (fun n => Eventually.of_forall (hb n))
    (Eventually.of_forall (fun y => hc.mul_left (μ y))) hdom
    (Eventually.of_forall (fun y => (hsn y).of_norm.hasSum))
  have hrow (n : ℕ) : (∫ y:Plane,F n y)=c n*momentCoefficient f n := by
    simp_rw [he]
    rw [integral_const_mul,(profile_monomial_integral hf hr hs n).2]
  simp_rw [hrow] at hh
  exact ⟨hInt,hh⟩

end EulerLean.Patch.RadialSeriesMean
