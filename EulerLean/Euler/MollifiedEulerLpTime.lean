import EulerLean.Euler.MollifiedEulerFTC

/-!
# Genuine L3 time increments of the actual mollified Euler field

Source: the time estimate preceding (6.7), PDF p.65. The literal smoothed
stress divergence is jointly a.e. strongly measurable: zero extension of
the actual continuous velocity on the closed slab and the SAME strongly
measurable pressure give an actual measurable convolution integrand.
The proved L3 section bound and genuine integral Minkowski apply BEFORE
the time average is identified with the actual velocity increment by FTC.

The resulting coefficient is the sum of the differentiated kernel L1 norms,
not their pointwise Hölder norms. Its inverse-radius scaling and the spatial
approximation estimate needed for the final one-half modulus are separate.
-/

noncomputable section
namespace EulerLean.Euler.MollifiedEulerLpTime

open Set Filter MeasureTheory Measure CompactConvolutionLp MollifiedMomentumTime MollifiedEulerFTC
open BoundedEulerTimeAverages CompactLabelTransport
open scoped ENNReal Topology Convolution

theorem aestronglyMeasurable_timeDerivative {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hP : StronglyMeasurable (Function.uncurry P))
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) :
    AEStronglyMeasurable (Function.uncurry (timeDerivative ρ u P)) (timeMeasure.prod volume) := by
  let u₀ : ℝ → Plane → Plane := fun t x =>
    (Icc (0 : ℝ) 1 ×ˢ (univ : Set Plane)).indicator (Function.uncurry u) (t, x)
  have hU : StronglyMeasurable (Function.uncurry u₀) := by
    have hm := hu.measurable_piecewise (g := fun _ => (0 : Plane)) continuousOn_const
      (measurableSet_Icc.prod MeasurableSet.univ)
    have heq : (Icc (0 : ℝ) 1 ×ˢ (univ : Set Plane)).piecewise
        (Function.uncurry u) (fun _ => 0) = Function.uncurry u₀ := by
      funext p
      rcases p with ⟨t, x⟩
      change (Icc (0 : ℝ) 1 ×ˢ (univ : Set Plane)).piecewise (Function.uncurry u) (fun _ => 0) (t, x) =
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set Plane)).indicator (Function.uncurry u) (t, x)
      by_cases hp : (t, x) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set Plane)
      · rw [piecewise_eq_of_mem _ _ _ hp, indicator_of_mem hp]
      · rw [piecewise_eq_of_notMem _ _ _ hp, indicator_of_notMem hp]
    rw [← heq]
    exact hm.stronglyMeasurable
  have hconv (k : Plane → ℝ) (hk : Continuous k) (l : Plane →L[ℝ] ℝ) (e : Plane) :
      StronglyMeasurable (fun p : ℝ × Plane => convolve k (MomentumStress.row l e (u₀ p.1) (P p.1)) p.2) := by
    have hrow : StronglyMeasurable (fun p : ℝ × Plane => MomentumStress.row l e (u₀ p.1) (P p.1) p.2) :=
      ((l.continuous.comp_stronglyMeasurable hU).smul hU).add (hP.smul_const e)
    have hmap : Measurable (fun p : (ℝ × Plane) × Plane => (p.1.1, p.1.2 - p.2)) :=
      (measurable_fst.fst).prodMk (measurable_fst.snd.sub measurable_snd)
    have hi : StronglyMeasurable (fun p : (ℝ × Plane) × Plane =>
        k p.2 • MomentumStress.row l e (u₀ p.1.1) (P p.1.1) (p.1.2 - p.2)) :=
      (hk.stronglyMeasurable.comp_measurable measurable_snd).smul (hrow.comp_measurable hmap)
    exact hi.integral_prod_right'
  have h₀ : StronglyMeasurable (Function.uncurry (timeDerivative ρ u₀ P)) := by
    have ha := hconv (SmoothedResidual.directionalKernel ρ 1)
      (SmoothedResidual.contDiff_directionalKernel hρ 1).continuous Complex.reCLM 1
    have hb := hconv (SmoothedResidual.directionalKernel ρ Complex.I)
      (SmoothedResidual.contDiff_directionalKernel hρ Complex.I).continuous Complex.imCLM Complex.I
    exact ha.neg.sub hb
  have ht : ∀ᵐ p : ℝ × Plane ∂(timeMeasure.prod volume), p.1 ∈ Icc (0 : ℝ) 1 :=
    (ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)).mpr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact Eventually.of_forall fun _ => Ioo_subset_Icc_self ht)
  apply h₀.aestronglyMeasurable.congr
  filter_upwards [ht] with p hp
  have heq : u₀ p.1 = u p.1 := by
    funext x
    change (Icc (0 : ℝ) 1 ×ˢ (univ : Set Plane)).indicator (Function.uncurry u) (p.1, x) = _
    exact indicator_of_mem (show (p.1, x) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set Plane) from ⟨hp, mem_univ x⟩) _
  change timeDerivative ρ u₀ P p.1 p.2 = timeDerivative ρ u P p.1 p.2
  unfold timeDerivative
  rw [heq]

/-- A genuine interval indicator time weight represents the original signed
interval integral on an increasing physical time interval. -/
theorem weighted_integral_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) (g : ℝ → E) :
    (∫ r, (Ioc s t).indicator (fun _ => (1 : ℝ)) r • g r ∂timeMeasure) = ∫ r in s..t, g r := by
  have hsub : Ioc s t ⊆ Icc (0 : ℝ) 1 := fun r hr => ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
  have heq : (fun r => (Ioc s t).indicator (fun _ => (1 : ℝ)) r • g r) = (Ioc s t).indicator g := by
    funext r
    by_cases hr : r ∈ Ioc s t
    · rw [indicator_of_mem hr, indicator_of_mem hr, one_smul]
    · rw [indicator_of_notMem hr, indicator_of_notMem hr, zero_smul]
  rw [heq, timeMeasure, Measure.restrict_congr_set Ioo_ae_eq_Icc,
    integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr hsub, intervalIntegral.integral_of_le hst]

def derivativeL1Bound (ρ : Plane → ℝ) : ℝ :=
  (eLpNorm (SmoothedResidual.directionalKernel ρ 1) 1 volume).toReal +
    (eLpNorm (SmoothedResidual.directionalKernel ρ Complex.I) 1 volume).toReal

def incrementConstant (q M R : ℝ) (ρ : Plane → ℝ) : ℝ :=
  derivativeL1Bound ρ *
    (CanonicalGlobalLp.l6Bound q M (BoundedEulerSupport.supportRadius q M R) ^ 2 +
      BoundedEulerPressureBounds.uniformBound q M R)

section Construction
variable {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
  {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
  {X : ℕ → ℝ → C(Labels R, Plane)}
  (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
  {P : ℝ → Plane → ℝ} (hP : JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P)
include h1 hTop hsupport hX hP

/-- Genuine Minkowski and the derived endpoint FTC give L3 membership and
the sharp L1-kernel time coefficient for the actual velocity increment. -/
theorem constructed_increment_bound {q M : ℝ} (hq : 2 < q)
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    MemLp (fun x => convolve ρ (BoundedEulerFlow.field w₀ R X t) x -
      convolve ρ (BoundedEulerFlow.field w₀ R X s) x) 3 volume ∧
      (eLpNorm (fun x => convolve ρ (BoundedEulerFlow.field w₀ R X t) x -
        convolve ρ (BoundedEulerFlow.field w₀ R X s) x) 3 volume).toReal ≤
        (t - s) * incrementConstant q M R ρ := by
  let u := BoundedEulerFlow.field w₀ R X
  let g := timeDerivative ρ u P
  let h : ℝ → ℝ := (Ioc s t).indicator (fun _ => 1)
  let C := incrementConstant q M R ρ
  have hC : 0 ≤ C := mul_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (add_nonneg (sq_nonneg _) (BoundedEulerPressureBounds.uniformBound_pos _ _ _).le)
  have hg : AEStronglyMeasurable (Function.uncurry g) (timeMeasure.prod volume) :=
    aestronglyMeasurable_timeDerivative
      (RegularizedVelocityLimit.limitVelocity_properties h1 hTop hsupport hX).2.1 hP.1 hρ
  have hsections : ∀ᵐ r ∂timeMeasure, MemLp (g r) (ENNReal.ofReal 3) volume ∧
      (eLpNorm (g r) (ENNReal.ofReal 3) volume).toReal ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hu6 := BoundedEulerSupport.memLp_six_field_and_bound h1 hTop hsupport hX hq hM r (Ioo_subset_Icc_self hr)
    have hp3 := BoundedEulerPressureBounds.pressure_bound_at h1 hTop hsupport hX hq hM hP r (Ioo_subset_Icc_self hr)
    have hd := memLp_timeDerivative_and_norm_bound hu6.1 hp3.1 hρ hc
    refine ⟨by simpa only [ENNReal.ofReal_ofNat] using hd.1, ?_⟩
    simp only [ENNReal.ofReal_ofNat]
    apply hd.2.trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ ENNReal.toReal_nonneg hu6.2 2) hp3.2)
      (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hh : Integrable h timeMeasure :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr (integrable_const (1 : ℝ))).mono_measure Measure.restrict_le_self
  have havg := TimeAveragedLp.weighted_average_memLp (p := 3) (by norm_num) hg hh hC hsections
  have heq (x : Plane) : (∫ r, h r • g r x ∂timeMeasure) =
      convolve ρ (u t) x - convolve ρ (u s) x :=
    (weighted_integral_eq_intervalIntegral hs ht hst _).trans
      ((constructed_integral_eq_sub h1 hTop hsupport hX hP hq hM hρ hc x).2 s hs t ht)
  have hcost : (∫ r, ‖h r‖ ∂timeMeasure) = t - s := by
    have heqNorm : (fun r => ‖h r‖) = fun r => h r • (1 : ℝ) := by
      funext r
      by_cases hr : r ∈ Ioc s t <;> simp [h, hr]
    rw [heqNorm, weighted_integral_eq_intervalIntegral hs ht hst]
    simp
  refine ⟨by simpa only [ENNReal.ofReal_ofNat] using havg.2.1.ae_eq (Eventually.of_forall heq), ?_⟩
  rw [← eLpNorm_congr_ae (Eventually.of_forall heq)]
  simpa only [ENNReal.ofReal_ofNat, hcost] using havg.2.2

theorem constructed_increment_bound_all {q M : ℝ} (hq : 2 < q)
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    MemLp (fun x => convolve ρ (BoundedEulerFlow.field w₀ R X t) x -
      convolve ρ (BoundedEulerFlow.field w₀ R X s) x) 3 volume ∧
      (eLpNorm (fun x => convolve ρ (BoundedEulerFlow.field w₀ R X t) x -
        convolve ρ (BoundedEulerFlow.field w₀ R X s) x) 3 volume).toReal ≤
        |t - s| * incrementConstant q M R ρ := by
  by_cases hst : s ≤ t
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using
      constructed_increment_bound h1 hTop hsupport hX hP hq hM hρ hc hs ht hst
  · have hts := le_of_not_ge hst
    have hr := constructed_increment_bound h1 hTop hsupport hX hP hq hM hρ hc ht hs hts
    have heq : (fun x => convolve ρ (BoundedEulerFlow.field w₀ R X t) x -
        convolve ρ (BoundedEulerFlow.field w₀ R X s) x) =
        -(fun x => convolve ρ (BoundedEulerFlow.field w₀ R X s) x -
          convolve ρ (BoundedEulerFlow.field w₀ R X t) x) := by
      funext x
      exact (neg_sub _ _).symm
    rw [heq, eLpNorm_neg]
    refine ⟨hr.1.neg, ?_⟩
    simpa only [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub] using hr.2

end Construction
end EulerLean.Euler.MollifiedEulerLpTime
