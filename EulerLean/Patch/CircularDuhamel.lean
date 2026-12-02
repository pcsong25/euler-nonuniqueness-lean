import EulerLean.Patch.CircularWienerGroup
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Genuine circular Duhamel integrals in the complete coefficient space

Source: the linear circular evolution used on PDF pages83--85. Strong
continuity and isometry give joint continuity in time and initial state.
Continuous forcing therefore has an actual Bochner-integrable Duhamel
integrand. Its norm bound uses the integral of the forcing norm, and
bounded coefficient evaluation commutes with this genuine integral.

No operator-norm continuity of the time-parametrized group, unbounded
generator equation or nonlinear contour evolution is asserted here.
-/

noncomputable section
namespace EulerLean.Patch.CircularDuhamel

open Set MeasureTheory WeightedWienerSpace CircularWienerGroup
open scoped Topology

theorem isometry_evolve (ε t : ℝ) : Isometry (evolve ε t) :=
  AddMonoidHomClass.isometry_of_norm (linearMap ε t) (norm_evolve ε t)

theorem continuous_evolve_joint (ε : ℝ) :
    Continuous (fun p : ℝ × Space ℤ => evolve ε p.1 p.2) :=
  continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun t => (isometry_evolve ε t).lipschitz) (continuous_evolve ε)

def duhamel (ε : ℝ) (F : ℝ → Space ℤ) (t : ℝ) : Space ℤ :=
  ∫ s in 0..t, evolve ε (t - s) (F s)

theorem continuousOn_integrand (ε : ℝ) {T : ℝ} {F : ℝ → Space ℤ}
    (hF : ContinuousOn F (Icc (0 : ℝ) T)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ContinuousOn (fun s : ℝ => evolve ε (t - s) (F s)) (Icc (0 : ℝ) t) := by
  have hp : ContinuousOn (fun s : ℝ => (t - s, F s)) (Icc (0 : ℝ) t) :=
    (show Continuous (fun s : ℝ => t - s) from continuous_const.sub continuous_id).continuousOn.prodMk
      (hF.mono (Icc_subset_Icc le_rfl ht.2))
  exact Continuous.comp_continuousOn
    (g := fun p : ℝ × Space ℤ => evolve ε p.1 p.2)
    (f := fun s : ℝ => (t - s, F s)) (continuous_evolve_joint ε) hp

theorem intervalIntegrable_integrand (ε : ℝ) {T : ℝ} {F : ℝ → Space ℤ}
    (hF : ContinuousOn F (Icc (0 : ℝ) T)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable (fun s : ℝ => evolve ε (t - s) (F s)) volume 0 t :=
  (continuousOn_integrand ε hF ht).intervalIntegrable_of_Icc ht.1

theorem initial (ε : ℝ) (F : ℝ → Space ℤ) : duhamel ε F 0 = 0 := by
  simp only [duhamel, intervalIntegral.integral_same]

theorem norm_duhamel_le (ε : ℝ) {T : ℝ} {F : ℝ → Space ℤ}
    (hF : ContinuousOn F (Icc (0 : ℝ) T)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖duhamel ε F t‖ ≤ ∫ s in 0..t, ‖F s‖ := by
  have hi := intervalIntegrable_integrand ε hF ht
  have hbound := intervalIntegral.norm_integral_le_integral_norm (μ := (volume : Measure ℝ)) ht.1
    (f := fun s : ℝ => evolve ε (t - s) (F s))
  simpa only [duhamel, norm_evolve] using hbound

theorem coefficients_duhamel (ε : ℝ) {T : ℝ} {F : ℝ → Space ℤ}
    (hF : ContinuousOn F (Icc (0 : ℝ) T)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (w : ℤ → ℝ) (m : ℤ) :
    IntervalIntegrable (fun s : ℝ =>
      CircularMultiplier.evolution ε (t - s) (coefficients w (F s)) m) volume 0 t ∧
      coefficients w (duhamel ε F t) m = ∫ s in 0..t,
        CircularMultiplier.evolution ε (t - s) (coefficients w (F s)) m := by
  have hc := continuousOn_integrand ε hF ht
  have hi := intervalIntegrable_integrand ε hF ht
  have heq (s : ℝ) : coefficientCLM w m (evolve ε (t - s) (F s)) =
      CircularMultiplier.evolution ε (t - s) (coefficients w (F s)) m := by
    rw [coefficientCLM_apply, coefficients_evolve]
  constructor
  · have hh := ((coefficientCLM w m).continuous.comp_continuousOn hc).intervalIntegrable_of_Icc
      (μ := (volume : Measure ℝ)) ht.1
    simpa only [Function.comp_def, heq] using hh
  · have hh := (coefficientCLM w m).intervalIntegral_comp_comm hi
    simpa only [heq, coefficientCLM_apply, duhamel] using hh.symm

end EulerLean.Patch.CircularDuhamel
