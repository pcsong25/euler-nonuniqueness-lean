import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Genuine logarithmic Markov conversion uniform in terminal parameters

Source PDF66, the last quantitative step of (6.8). Raw ENNReal Markov
bounds the actual displacement superlevel by its logarithmic integral,
using a genuinely positive finite log threshold. No finite real integral
is inferred from a totalized value. A positive scale tending to zero gives
ONE index bound before ALL parameter values. The source choice
scale_n=(n+1)^(-1)+error_n is proved positive, tends to zero, and makes
error_n/scale_n<=1, before the uniform measure estimate is applied.

The actual logarithmic flow/cost inequality must be proved separately.
This generic measure conversion assumes that genuine RAW bound explicitly;
it constructs no flow and claims no full Lemma6.4 or inverse convergence
from vorticity data alone. The index set can be all terminal times.
-/

noncomputable section
namespace EulerLean.LogarithmicMarkov
open MeasureTheory Set Filter
open scoped Topology
open scoped ENNReal

theorem log_threshold_pos {δ ε : ℝ} (hδ : 0<δ) (hε : 0<ε) : 0<Real.log (1+ε/δ) :=
  Real.log_pos (by have := div_pos hε hδ;linarith)

theorem measure_gap_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d : α → ℝ} (hd : AEMeasurable d μ) {δ ε : ℝ} (hδ : 0<δ) (hε : 0<ε) :
    μ {x | ε<d x} ≤ (∫⁻ x, ENNReal.ofReal (Real.log (1+d x/δ)) ∂μ)/
      ENNReal.ofReal (Real.log (1+ε/δ)) := by
  have hm : AEMeasurable (fun x => ENNReal.ofReal (Real.log (1+d x/δ))) μ :=
    (hd.div_const δ |>.const_add 1 |>.log).ennreal_ofReal
  have hsub : {x | ε<d x} ⊆ {x | ENNReal.ofReal (Real.log (1+ε/δ))≤
      ENNReal.ofReal (Real.log (1+d x/δ))} := by
    intro x hx
    exact ENNReal.ofReal_le_ofReal (Real.log_le_log (by positivity)
      (add_le_add (le_refl 1) (div_le_div_of_nonneg_right hx.le hδ.le)))
  exact (measure_mono hsub).trans (meas_ge_le_lintegral_div hm
    (ENNReal.ofReal_pos.mpr (log_threshold_pos hδ hε)).ne' ENNReal.ofReal_ne_top)

theorem tendsto_inverse_log {a : ℕ → ℝ} (ha : ∀ n, 0<a n)
    (hlim : Tendsto a atTop (𝓝 0)) {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n => (Real.log (1+ε/a n))⁻¹) atTop (𝓝 0) := by
  have hwithin : Tendsto a atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall ha⟩
  have hi := tendsto_inv_nhdsGT_zero.comp hwithin
  have hd : Tendsto (fun n => ε/a n) atTop atTop := by
    simpa only [div_eq_mul_inv,Function.comp_def] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => ε) atTop (𝓝 ε)).pos_mul_atTop hε hi
  have hs : Tendsto (fun n => 1+ε/a n) atTop atTop := tendsto_const_nhds.add_atTop hd
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hs)

/-- One raw logarithmic bound before all parameter indices gives one index
bound before all parameters in the resulting convergence in measure. -/
theorem uniform_measure_small {α I : Type*} [MeasurableSpace α] {μ : Measure α}
    {d : ℕ → I → α → ℝ} (hd : ∀ n i, AEMeasurable (d n i) μ)
    {a : ℕ → ℝ} (ha : ∀ n, 0<a n) (halim : Tendsto a atTop (𝓝 0))
    {C : ℝ}
    (hcost : ∀ n i, (∫⁻ x, ENNReal.ofReal (Real.log (1+d n i x/a n)) ∂μ)≤ENNReal.ofReal C) :
    ∀ ε : ℝ, 0<ε → ∀ η : ℝ, 0<η → ∀ᶠ n in atTop, ∀ i, μ {x | ε<d n i x}<ENNReal.ofReal η := by
  intro ε hε η hη
  have hz : Tendsto (fun n => C/Real.log (1+ε/a n)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inverse_log ha halim hε).const_mul C
  filter_upwards [hz.eventually (gt_mem_nhds hη)] with n hn
  intro i
  have hb := (measure_gap_le (hd n i) (ha n) hε).trans
    (ENNReal.div_le_div_right (hcost n i) _)
  rw [← ENNReal.ofReal_div_of_pos (log_threshold_pos (ha n) hε)] at hb
  exact hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hη).mpr hn)

def scale (D : ℕ → ℝ) (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹+D n

theorem scale_pos {D : ℕ → ℝ} (hD : ∀ n, 0≤D n) (n : ℕ) : 0<scale D n := by
  exact add_pos_of_pos_of_nonneg (inv_pos.mpr (by positivity)) (hD n)

theorem scale_tendsto_zero {D : ℕ → ℝ} (hD : Tendsto D atTop (𝓝 0)) :
    Tendsto (scale D) atTop (𝓝 0) := by
  unfold scale
  simpa only [one_div,add_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).add hD

theorem error_div_scale_le_one {D : ℕ → ℝ} (hD : ∀ n, 0≤D n) (n : ℕ) : D n/scale D n≤1 := by
  apply (div_le_iff₀ (scale_pos hD n)).mpr
  have hp : 0≤((n:ℝ)+1)⁻¹ := inv_nonneg.mpr (by positivity)
  dsimp only [scale]
  linarith only [hp]

/-- The positive flow scale is chosen ONCE before every parameter index. -/
theorem uniform_measure_small_of_error {α I : Type*} [MeasurableSpace α] {μ : Measure α}
    {d : ℕ → I → α → ℝ} (hd : ∀ n i, AEMeasurable (d n i) μ)
    {D : ℕ → ℝ} (hD : ∀ n, 0≤D n) (hlim : Tendsto D atTop (𝓝 0)) {C : ℝ}
    (hcost : ∀ n i, (∫⁻ x, ENNReal.ofReal (Real.log (1+d n i x/scale D n)) ∂μ)≤
      ENNReal.ofReal (C+D n/scale D n)) :
    ∀ ε : ℝ, 0<ε → ∀ η : ℝ, 0<η → ∀ᶠ n in atTop, ∀ i, μ {x | ε<d n i x}<ENNReal.ofReal η := by
  apply uniform_measure_small hd (scale_pos hD) (scale_tendsto_zero hlim) (C:=C+1)
  intro n i
  exact (hcost n i).trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (error_div_scale_le_one hD n)))

end EulerLean.LogarithmicMarkov
