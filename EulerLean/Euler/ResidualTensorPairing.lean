import EulerLean.Euler.SmoothedTimeMomentum
import EulerLean.Euler.TensorMomentumTests
import EulerLean.Euler.SmoothedResidualDifferentiation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Actual tensor testing of the time-averaged momentum residual

Spatial Hölder and the integrable time weights give absolute integrability
before convolution/time exchange. The resulting vector integral is paired
with a real coordinate to recover the genuine weak momentum density. The
final constructed-field wrapper derives every spatial norm bound from the
initial data and the same genuine joint pressure.
-/

noncomputable section

namespace EulerLean.Euler.ResidualTensorPairing

open Set Filter MeasureTheory BoundedEulerTimeAverages SmoothedTimeMomentum CompactConvolutionLp
open scoped ENNReal

def vectorDensity (u : ℝ → Plane → Plane) (P : ℝ → Plane → ℝ)
    (h : ℝ → ℝ) (ρ : Plane → ℝ) (x : Plane) (z : ℝ × Plane) : Plane :=
  deriv h z.1 • (ρ (x - z.2) • u z.1 z.2) -
    h z.1 • (SmoothedResidual.directionalKernel ρ 1 (x - z.2) •
      MomentumStress.row Complex.reCLM 1 (u z.1) (P z.1) z.2) -
    h z.1 • (SmoothedResidual.directionalKernel ρ Complex.I (x - z.2) •
      MomentumStress.row Complex.imCLM Complex.I (u z.1) (P z.1) z.2)

theorem inner_vectorDensity (u : ℝ → Plane → Plane) (P : ℝ → Plane → ℝ)
    {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (x e : Plane) (z : ℝ × Plane) :
    inner ℝ (vectorDensity u P h ρ x z) e =
      WeakEquation.momentumDensity u P (TensorMomentumTests.vectorTest h ρ x e) z := by
  rw [TensorMomentumTests.momentumDensity_vectorTest u P hh hρ x e z,
    ConvectionIntegration.fderiv_apply_coordinates ρ (x - z.2) (u z.1 z.2),
    ConvectionIntegration.fderiv_apply_coordinates ρ (x - z.2) e]
  simp only [vectorDensity, MomentumStress.row, SmoothedResidual.directionalKernel,
    inner_sub_left, inner_smul_left, inner_add_left]
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.reCLM_apply,
    Complex.imCLM_apply]
  simp only [starRingEnd_apply, star_trivial]
  ring

theorem convolve_average {F : ℝ → Plane → Plane}
    (hF : AEStronglyMeasurable (Function.uncurry F) (timeMeasure.prod volume))
    {p : ℝ} (hp : 1 < p) {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ᵐ t ∂timeMeasure, MemLp (F t) (ENNReal.ofReal p) volume ∧
      (eLpNorm (F t) (ENNReal.ofReal p) volume).toReal ≤ C)
    {h : ℝ → ℝ} (hh : Integrable h timeMeasure)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    Integrable (fun z : ℝ × Plane => h z.1 • (ρ (x - z.2) • F z.1 z.2)) (timeMeasure.prod volume) ∧
      convolve ρ (fun y => ∫ t, h t • F t y ∂timeMeasure) x =
        ∫ t, h t • convolve ρ (F t) x ∂timeMeasure := by
  have : ENNReal.HolderTriple (ENNReal.ofReal (Real.conjExponent p)) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp).symm.ennrealOfReal
  exact TimeConvolutionFubini.convolve_time_average (r := ENNReal.ofReal (Real.conjExponent p)) hF hh
    (hρ.continuous.memLp_of_hasCompactSupport hc) hC hs x

theorem residual_eq_vector_integral {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    (hu : AEStronglyMeasurable (Function.uncurry u) (timeMeasure.prod volume))
    (hP : AEStronglyMeasurable (Function.uncurry P) (timeMeasure.prod volume))
    {C6 C2 : ℝ} (hC6 : 0 ≤ C6) (hC2 : 0 ≤ C2)
    (hu6 : ∀ᵐ t ∂timeMeasure, MemLp (u t) 6 volume ∧ (eLpNorm (u t) 6 volume).toReal ≤ C6)
    (hs1 : ∀ᵐ t ∂timeMeasure, MemLp (MomentumStress.row Complex.reCLM 1 (u t) (P t)) 2 volume ∧
      (eLpNorm (MomentumStress.row Complex.reCLM 1 (u t) (P t)) 2 volume).toReal ≤ C2)
    (hsi : ∀ᵐ t ∂timeMeasure, MemLp (MomentumStress.row Complex.imCLM Complex.I (u t) (P t)) 2 volume ∧
      (eLpNorm (MomentumStress.row Complex.imCLM Complex.I (u t) (P t)) 2 volume).toReal ≤ C2)
    {h : ℝ → ℝ} (hh : Integrable h timeMeasure) (hdh : Integrable (deriv h) timeMeasure)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    Integrable (vectorDensity u P h ρ x) (timeMeasure.prod volume) ∧
      SmoothedTimeMomentum.residual u P h ρ x =
        ∫ z : ℝ × Plane, vectorDensity u P h ρ x z ∂(timeMeasure.prod volume) := by
  have ha := convolve_average hu (by norm_num : (1 : ℝ) < 6) hC6
    (by simpa only [ENNReal.ofReal_ofNat] using hu6) hdh hρ hc x
  have hb := convolve_average (F := fun t => MomentumStress.row Complex.reCLM 1 (u t) (P t))
    (MomentumStress.aestronglyMeasurable_row hu hP Complex.reCLM 1)
    (by norm_num : (1 : ℝ) < 2) hC2 (by simpa only [ENNReal.ofReal_ofNat] using hs1) hh
    (SmoothedResidual.contDiff_directionalKernel hρ 1) (SmoothedResidual.hasCompactSupport_directionalKernel hc 1) x
  have hi := convolve_average (F := fun t => MomentumStress.row Complex.imCLM Complex.I (u t) (P t))
    (MomentumStress.aestronglyMeasurable_row hu hP Complex.imCLM Complex.I)
    (by norm_num : (1 : ℝ) < 2) hC2 (by simpa only [ENNReal.ofReal_ofNat] using hsi) hh
    (SmoothedResidual.contDiff_directionalKernel hρ Complex.I)
    (SmoothedResidual.hasCompactSupport_directionalKernel hc Complex.I) x
  have hj := (ha.1.sub hb.1).sub hi.1
  refine ⟨hj, ?_⟩
  change convolve ρ (velocityAverage u h) x -
    convolve (SmoothedResidual.directionalKernel ρ 1) (stressAverage u P h Complex.reCLM 1) x -
    convolve (SmoothedResidual.directionalKernel ρ Complex.I) (stressAverage u P h Complex.imCLM Complex.I) x = _
  unfold velocityAverage stressAverage
  rw [ha.2, hb.2, hi.2]
  have hsplit : (∫ z : ℝ × Plane, vectorDensity u P h ρ x z ∂(timeMeasure.prod volume)) =
      (∫ z : ℝ × Plane, deriv h z.1 • (ρ (x - z.2) • u z.1 z.2) ∂(timeMeasure.prod volume)) -
      (∫ z : ℝ × Plane, h z.1 • (SmoothedResidual.directionalKernel ρ 1 (x - z.2) •
        MomentumStress.row Complex.reCLM 1 (u z.1) (P z.1) z.2) ∂(timeMeasure.prod volume)) -
      (∫ z : ℝ × Plane, h z.1 • (SmoothedResidual.directionalKernel ρ Complex.I (x - z.2) •
        MomentumStress.row Complex.imCLM Complex.I (u z.1) (P z.1) z.2) ∂(timeMeasure.prod volume)) := by
    exact (integral_sub (ha.1.sub hb.1) hi.1).trans
      (congrArg (fun a : Plane => a - ∫ z : ℝ × Plane,
        h z.1 • (SmoothedResidual.directionalKernel ρ Complex.I (x - z.2) •
          MomentumStress.row Complex.imCLM Complex.I (u z.1) (P z.1) z.2) ∂(timeMeasure.prod volume))
        (integral_sub ha.1 hb.1))
  rw [hsplit, integral_prod _ ha.1, integral_prod _ hb.1, integral_prod _ hi.1]
  simp only [CompactConvolutionLp.convolve, convolution_eq_swap,
    ContinuousLinearMap.lsmul_apply, integral_smul]

theorem constructed_bounds {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {X : ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
    {P : ℝ → Plane → ℝ} (hP : JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P) :
    ∃ C6 C2 : ℝ, 0 ≤ C6 ∧ 0 ≤ C2 ∧
      AEStronglyMeasurable (Function.uncurry (BoundedEulerFlow.field w₀ R X)) (timeMeasure.prod volume) ∧
      (∀ᵐ t ∂timeMeasure, MemLp (BoundedEulerFlow.field w₀ R X t) 6 volume ∧
        (eLpNorm (BoundedEulerFlow.field w₀ R X t) 6 volume).toReal ≤ C6) ∧
      (∀ᵐ t ∂timeMeasure, MemLp (MomentumStress.row Complex.reCLM 1 (BoundedEulerFlow.field w₀ R X t) (P t)) 2 volume ∧
        (eLpNorm (MomentumStress.row Complex.reCLM 1 (BoundedEulerFlow.field w₀ R X t) (P t)) 2 volume).toReal ≤ C2) ∧
      (∀ᵐ t ∂timeMeasure, MemLp (MomentumStress.row Complex.imCLM Complex.I (BoundedEulerFlow.field w₀ R X t) (P t)) 2 volume ∧
        (eLpNorm (MomentumStress.row Complex.imCLM Complex.I (BoundedEulerFlow.field w₀ R X t) (P t)) 2 volume).toReal ≤ C2) := by
  let M := (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal 3) volume).toReal
  let C4 := CanonicalFarIntegrability.l4Bound 3 M (BoundedEulerSupport.supportRadius 3 M R)
  let C6 := CanonicalGlobalLp.l6Bound 3 M (BoundedEulerSupport.supportRadius 3 M R)
  have h4 := BoundedEulerTimeAverages.memLp_four_field_and_bound h1 hTop hsupport hX
    (q := 3) (by norm_num) (le_refl M)
  have h6 := BoundedEulerSupport.memLp_six_field_and_bound h1 hTop hsupport hX
    (q := 3) (by norm_num) (le_refl M)
  have hU : AEStronglyMeasurable (Function.uncurry (BoundedEulerFlow.field w₀ R X))
      (timeMeasure.prod volume) := by
    rw [← Flow.spacetimeVolume_eq_restrictedTime_prod]
    exact BoundedEulerTransport.velocity_measurable h1 hTop hsupport hX
  refine ⟨C6, 5 * C4 ^ 2, (CanonicalGlobalLp.l6Bound_pos _ _ _).le, by positivity, hU, ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact h6 t (Ioo_subset_Icc_self ht)
  all_goals
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hp := hP.2.2.2 t (Ioo_subset_Icc_self ht)
    have hu := h4 t (Ioo_subset_Icc_self ht)
    have hPC : (eLpNorm (P t) 2 volume).toReal ≤ 4 * C4 ^ 2 :=
      hp.2.1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ENNReal.toReal_nonneg hu.2 2) (by norm_num))
    have hr := MomentumStress.coordinate_rows_memLp_and_bound hu.1 hp.1 hu.2 hPC
  · exact hr.1
  · exact hr.2

theorem integrable_time_weights {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hc : HasCompactSupport h) :
    Integrable h timeMeasure ∧ Integrable (deriv h) timeMeasure := by
  refine ⟨(hh.continuous.integrable_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self, ?_⟩
  exact ((hh.continuous_deriv (by simp)).integrable_of_hasCompactSupport hc.deriv).mono_measure
    Measure.restrict_le_self

theorem inner_residual_eq_momentum {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {X : ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
    {P : ℝ → Plane → ℝ} (hP : JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P)
    {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x e : Plane) :
    Integrable (WeakEquation.momentumDensity (BoundedEulerFlow.field w₀ R X) P
      (TensorMomentumTests.vectorTest h ρ x e)) WeakEquation.spacetimeVolume ∧
      inner ℝ (SmoothedTimeMomentum.residual (BoundedEulerFlow.field w₀ R X) P h ρ x) e =
        ∫ z, WeakEquation.momentumDensity (BoundedEulerFlow.field w₀ R X) P
          (TensorMomentumTests.vectorTest h ρ x e) z ∂WeakEquation.spacetimeVolume := by
  obtain ⟨C6, C2, hC6, hC2, hU, hu6, hs1, hsi⟩ := constructed_bounds h1 hTop hsupport hX hP
  obtain ⟨hhi, hdhi⟩ := integrable_time_weights hh hhc
  obtain ⟨hi, heq⟩ := residual_eq_vector_integral hU hP.1.aestronglyMeasurable hC6 hC2 hu6 hs1 hsi hhi hdhi hρ hc x
  have hl := (innerSL ℝ e).integrable_comp hi
  have hpoint (z : ℝ × Plane) :
      (innerSL ℝ e) (vectorDensity (BoundedEulerFlow.field w₀ R X) P h ρ x z) =
        WeakEquation.momentumDensity (BoundedEulerFlow.field w₀ R X) P
          (TensorMomentumTests.vectorTest h ρ x e) z := by
    change inner ℝ e (vectorDensity (BoundedEulerFlow.field w₀ R X) P h ρ x z) = _
    rw [real_inner_comm]
    exact inner_vectorDensity _ _ hh hρ x e z
  rw [Flow.spacetimeVolume_eq_restrictedTime_prod]
  refine ⟨hl.congr (Eventually.of_forall hpoint), ?_⟩
  rw [heq, real_inner_comm]
  exact ((innerSL ℝ e).integral_comp_comm hi).symm.trans
    (integral_congr_ae (Eventually.of_forall hpoint))

theorem memLp_averages {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {X : ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
    {P : ℝ → Plane → ℝ} (hP : JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P)
    {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h) :
    MemLp (velocityAverage (BoundedEulerFlow.field w₀ R X) h) 6 volume ∧
      MemLp (stressAverage (BoundedEulerFlow.field w₀ R X) P h Complex.reCLM 1) 2 volume ∧
      MemLp (stressAverage (BoundedEulerFlow.field w₀ R X) P h Complex.imCLM Complex.I) 2 volume := by
  obtain ⟨C6, C2, hC6, hC2, hU, hu6, hs1, hsi⟩ := constructed_bounds h1 hTop hsupport hX hP
  obtain ⟨hhi, hdhi⟩ := integrable_time_weights hh hhc
  have ha := TimeAveragedLp.weighted_average_memLp (p := 6) (by norm_num) hU hdhi hC6
    (by simpa only [ENNReal.ofReal_ofNat] using hu6)
  have hb := TimeAveragedLp.weighted_average_memLp (F := fun t =>
      MomentumStress.row Complex.reCLM 1 (BoundedEulerFlow.field w₀ R X t) (P t))
    (p := 2) (by norm_num) (MomentumStress.aestronglyMeasurable_row hU hP.1.aestronglyMeasurable _ _)
    hhi hC2 (by simpa only [ENNReal.ofReal_ofNat] using hs1)
  have hi := TimeAveragedLp.weighted_average_memLp (F := fun t =>
      MomentumStress.row Complex.imCLM Complex.I (BoundedEulerFlow.field w₀ R X t) (P t))
    (p := 2) (by norm_num) (MomentumStress.aestronglyMeasurable_row hU hP.1.aestronglyMeasurable _ _)
    hhi hC2 (by simpa only [ENNReal.ofReal_ofNat] using hsi)
  refine ⟨?_, ?_, ?_⟩
  · unfold velocityAverage
    simpa only [ENNReal.ofReal_ofNat] using ha.2.1
  · unfold stressAverage
    simpa only [ENNReal.ofReal_ofNat] using hb.2.1
  · unfold stressAverage
    simpa only [ENNReal.ofReal_ofNat] using hi.2.1

theorem inner_fderiv_residual_eq_momentum {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {X : ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
    {P : ℝ → Plane → ℝ} (hP : JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P)
    {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x v e : Plane) :
    Integrable (WeakEquation.momentumDensity (BoundedEulerFlow.field w₀ R X) P
      (TensorMomentumTests.vectorTest h (SmoothedResidual.directionalKernel ρ v) x e)) WeakEquation.spacetimeVolume ∧
      inner ℝ (fderiv ℝ (SmoothedTimeMomentum.residual (BoundedEulerFlow.field w₀ R X) P h ρ) x v) e =
        ∫ z, WeakEquation.momentumDensity (BoundedEulerFlow.field w₀ R X) P
          (TensorMomentumTests.vectorTest h (SmoothedResidual.directionalKernel ρ v) x e) z ∂WeakEquation.spacetimeVolume := by
  have hp := inner_residual_eq_momentum h1 hTop hsupport hX hP hh hhc
    (SmoothedResidual.contDiff_directionalKernel hρ v) (SmoothedResidual.hasCompactSupport_directionalKernel hc v) x e
  obtain ⟨ha, hb, hi⟩ := memLp_averages h1 hTop hsupport hX hP hh hhc
  have he := SmoothedResidualDifferentiation.fderiv_residual_eq_directionalKernel hρ hc ha hb hi x v
  exact ⟨hp.1, (congrArg (fun a : Plane => inner ℝ a e) he).trans hp.2⟩

end EulerLean.Euler.ResidualTensorPairing
