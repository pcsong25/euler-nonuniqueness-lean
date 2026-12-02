import EulerLean.Euler.MomentumStress
import EulerLean.Euler.SmoothedResidual
import EulerLean.Euler.TimeConvolutionFubini

/-!
# The actual smoothed time-averaged momentum residual

One joint pressure is chosen before all time tests and spatial kernels.
Its genuine time averages, together with the actual velocity and quadratic
averages, imply all smoothing and decay prerequisites of div-curl rigidity.
Zero divergence and curl of this Euler residual are still separate proof
obligations; this module does not infer them from these norm properties.
-/

noncomputable section

namespace EulerLean.Euler.SmoothedTimeMomentum

open Set Filter MeasureTheory BoundedEulerTimeAverages CompactLabelTransport
open scoped ENNReal

def velocityAverage (u : ℝ → Plane → Plane) (h : ℝ → ℝ) (x : Plane) : Plane :=
  ∫ t, deriv h t • u t x ∂timeMeasure

def stressAverage (u : ℝ → Plane → Plane) (P : ℝ → Plane → ℝ) (h : ℝ → ℝ)
    (l : Plane →L[ℝ] ℝ) (e x : Plane) : Plane :=
  ∫ t, h t • MomentumStress.row l e (u t) (P t) x ∂timeMeasure

def residual (u : ℝ → Plane → Plane) (P : ℝ → Plane → ℝ) (h : ℝ → ℝ)
    (ρ : Plane → ℝ) : Plane → Plane :=
  SmoothedResidual.residual ρ (velocityAverage u h)
    (stressAverage u P h Complex.reCLM 1) (stressAverage u P h Complex.imCLM Complex.I)

/-- The actual time integral equals the sum of the genuine row and
pressure averages almost everywhere, after both time integrabilities. -/
theorem stressAverage_ae_eq {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ} {h : ℝ → ℝ}
    (l : Plane →L[ℝ] ℝ) (e : Plane)
    (hr : ∀ᵐ x ∂(volume : Measure Plane),
      Integrable (fun t => h t • (l (u t x) • u t x)) timeMeasure)
    (hP : ∀ᵐ x ∂(volume : Measure Plane), Integrable (fun t => h t • P t x) timeMeasure) :
    stressAverage u P h l e =ᵐ[volume] fun x =>
      (∫ t, h t • (l (u t x) • u t x) ∂timeMeasure) +
        (∫ t, h t • P t x ∂timeMeasure) • e := by
  filter_upwards [hr, hP] with x hx hp
  change (∫ t, h t • (l (u t x) • u t x + P t x • e) ∂timeMeasure) = _
  simp_rw [smul_add]
  rw [integral_add hx (by simpa only [smul_smul, smul_eq_mul] using hp.smul_const e)]
  congr 1
  simp_rw [smul_smul]
  exact integral_smul_const (fun t => h t * P t x) e

theorem memLp_stressAverage {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ} {h : ℝ → ℝ}
    (l : Plane →L[ℝ] ℝ) (e : Plane) {C D : ℝ}
    (hr : AverageBound 2 C (fun t x => l (u t x) • u t x) h)
    (hP : AverageBound 2 D P h) : MemLp (stressAverage u P h l e) 2 volume := by
  have hpv := hP.2.1.continuousLinearMap_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight e)
  have hm := hr.2.1.add hpv
  have h : MemLp (fun x => (∫ t, h t • (l (u t x) • u t x) ∂timeMeasure) +
      (∫ t, h t • P t x ∂timeMeasure) • e) 2 volume := by
    convert! hm using 1
    norm_num
  exact h.ae_eq (stressAverage_ae_eq l e hr.1 hP.1).symm

theorem residual_properties {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ} {h : ℝ → ℝ}
    {C4 C6 : ℝ}
    (hA : AverageBound 6 C6 u (deriv h))
    (hR : AverageBound 2 (C4 ^ 2) (fun t x => (u t x).re • u t x) h)
    (hI : AverageBound 2 (C4 ^ 2) (fun t x => (u t x).im • u t x) h)
    (hP : AverageBound 2 (4 * C4 ^ 2) P h)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    ContDiff ℝ (⊤ : ℕ∞) (residual u P h ρ) ∧
      Bornology.IsBounded (range (residual u P h ρ)) := by
  have ha : MemLp (velocityAverage u h) 6 volume := by
    change MemLp (fun x => ∫ t, deriv h t • u t x ∂timeMeasure) 6 volume
    simpa only [ENNReal.ofReal_ofNat] using hA.2.1
  have hr := memLp_stressAverage Complex.reCLM 1 hR hP
  have hi := memLp_stressAverage Complex.imCLM Complex.I hI hP
  have hs := SmoothedResidual.properties hρ hc ha hr hi
  exact ⟨hs.1, hs.2.1⟩

/-- Initial data and the already constructed regularized family discharge
all average hypotheses for the SAME pressure, before every h and ρ. -/
theorem exists_pressure_with_smooth_residuals {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {X : ℕ → ℝ → C(Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n)) :
    ∃ P : ℝ → Plane → ℝ,
      JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P ∧
      ∀ h : ℝ → ℝ, Integrable h timeMeasure → Integrable (deriv h) timeMeasure →
        ∀ ρ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ →
          ContDiff ℝ (⊤ : ℕ∞) (residual (BoundedEulerFlow.field w₀ R X) P h ρ) ∧
            Bornology.IsBounded (range (residual (BoundedEulerFlow.field w₀ R X) P h ρ)) := by
  obtain ⟨P, C4, C6, _, _, hP, havg⟩ :=
    BoundedEulerTimeAverages.exists_pressure_and_averages h1 hTop hsupport hX
  refine ⟨P, hP, ?_⟩
  intro h hh hdh ρ hρ hc
  have ha := havg (deriv h) hdh
  have hb := havg h hh
  exact residual_properties ha.1 hb.2.1 hb.2.2.1 hb.2.2.2 hρ hc

end EulerLean.Euler.SmoothedTimeMomentum
