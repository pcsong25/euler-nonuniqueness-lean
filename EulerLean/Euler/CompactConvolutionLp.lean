import EulerLean.Foundation.Plane
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.Unique
import EulerLean.Imported.LeanPDE.IntegralMinkowski

/-!
# Actual smooth compact-kernel convolutions of Lp data

The scalar kernel may be signed. Genuine pointwise Bochner integrability
comes from compact convolution and actual local integrability of the data.
Smoothness differentiates the actual compact kernel; no smoothness of the
data or of a future momentum residual is assumed. Conjugate Hölder gives
an actual pointwise bound and bounded range. The audited integral Minkowski
result gives the L1-kernel/Lp Young bound from the genuine joint measurable
convolution integrand and its translated section norms. The output space
is explicitly complete in every public declaration.
-/

noncomputable section

namespace EulerLean.Euler.CompactConvolutionLp

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ENNReal Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def convolve [CompleteSpace E] (ρ : Plane → ℝ) (f : Plane → E) : Plane → E :=
  ρ ⋆[lsmul ℝ ℝ, volume] f

theorem integrable_integrand [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Plane → E}
    (hf : MemLp f p volume) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    Integrable (fun y : Plane => ρ y • f (x - y)) volume :=
  hc.convolutionExists_left (lsmul ℝ ℝ) hρ.continuous (hf.locallyIntegrable hp) x

theorem contDiff_convolve [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Plane → E}
    (hf : MemLp f p volume) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    ContDiff ℝ (⊤ : ℕ∞) (convolve ρ f) :=
  hc.contDiff_convolution_left (lsmul ℝ ℝ) hρ (hf.locallyIntegrable hp)

/-- Genuine conjugate Hölder applies after a measure-preserving reflected
translation of the actual Lp datum. Both seminorms are finite first. -/
theorem integrable_and_norm_le_of_holder [CompleteSpace E] {p r : ℝ≥0∞} [ENNReal.HolderTriple r p 1]
    {f : Plane → E} (hf : MemLp f p volume) {ρ : Plane → ℝ} (hρ : MemLp ρ r volume) (x : Plane) :
    Integrable (fun y : Plane => ρ y • f (x - y)) volume ∧
      ‖convolve ρ f x‖ ≤ (eLpNorm ρ r volume).toReal * (eLpNorm f p volume).toReal := by
  have hm := (volume : Measure Plane).measurePreserving_sub_left x
  have hfx := hf.comp_measurePreserving hm
  have hpint : MemLp (fun y : Plane => ρ y • f (x - y)) 1 volume := hfx.smul hρ
  refine ⟨memLp_one_iff_integrable.mp hpint, ?_⟩
  have hnorm : eLpNorm (fun y : Plane => f (x - y)) p volume = eLpNorm f p volume :=
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hm
  have h := eLpNorm_smul_le_mul_eLpNorm (p := r) (q := p) (r := 1) hfx.aestronglyMeasurable hρ.aestronglyMeasurable
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hρ.eLpNorm_ne_top hfx.eLpNorm_ne_top) h
  simp only [Function.comp_def] at hreal
  rw [ENNReal.toReal_mul, hnorm] at hreal
  change ‖∫ y : Plane, ρ y • f (x - y)‖ ≤ _
  refine (norm_integral_le_lintegral_norm _).trans ?_
  simp only [eLpNorm_one_eq_lintegral_enorm] at hreal
  convert! hreal using 1
  congr 1
  apply lintegral_congr
  intro y
  change ENNReal.ofReal ‖ρ y • f (x - y)‖ = ‖ρ y • f (x - y)‖ₑ
  exact ofReal_norm _

theorem bounded_range_of_holder [CompleteSpace E] {p r : ℝ≥0∞} [ENNReal.HolderTriple r p 1]
    {f : Plane → E} (hf : MemLp f p volume) {ρ : Plane → ℝ} (hρ : MemLp ρ r volume) :
    Bornology.IsBounded (Set.range (convolve ρ f)) := by
  apply (Metric.isBounded_closedBall (x := (0 : E))
    (r := (eLpNorm ρ r volume).toReal * (eLpNorm f p volume).toReal)).subset
  rintro _ ⟨x, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (integrable_and_norm_le_of_holder hf hρ x).2

theorem bounded_range_convolve_gt_one [CompleteSpace E] {p : ℝ} (hp : 1 < p) {f : Plane → E}
    (hf : MemLp f (ENNReal.ofReal p) volume) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    Bornology.IsBounded (Set.range (convolve ρ f)) := by
  have : ENNReal.HolderTriple (ENNReal.ofReal (Real.conjExponent p)) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp).symm.ennrealOfReal
  exact bounded_range_of_holder (r := ENNReal.ofReal (Real.conjExponent p)) hf
    (hρ.continuous.memLp_of_hasCompactSupport hc)

theorem bounded_range_convolve [CompleteSpace E] {p : ℝ} (hp : 1 ≤ p) {f : Plane → E}
    (hf : MemLp f (ENNReal.ofReal p) volume) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    Bornology.IsBounded (Set.range (convolve ρ f)) := by
  rcases eq_or_lt_of_le hp with heq | hlt
  · subst p
    have : ENNReal.HolderTriple ⊤ 1 1 := ⟨by norm_num⟩
    have hf1 : MemLp f 1 volume := by simpa only [ENNReal.ofReal_one] using hf
    exact bounded_range_of_holder (r := ⊤) hf1 (hρ.continuous.memLp_of_hasCompactSupport hc)
  · exact bounded_range_convolve_gt_one hlt hf hρ hc

/-- The actual section norm uses only scalar multiplication and a genuine
measure-preserving spatial translation. -/
theorem eLpNorm_integrand_section [CompleteSpace E] {p : ℝ≥0∞} {f : Plane → E}
    (hf : MemLp f p volume) (ρ : Plane → ℝ) (y : Plane) :
    eLpNorm (fun x : Plane => ρ y • f (x - y)) p volume = ‖ρ y‖ₑ * eLpNorm f p volume := by
  rw [show (fun x : Plane => ρ y • f (x - y)) = ρ y • (fun x : Plane => f (x - y)) by rfl,
    eLpNorm_const_smul]
  have hm : MeasurePreserving (fun x : Plane => x - y) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure Plane) (-y)
  have heq : eLpNorm (fun x : Plane => f (x - y)) p volume = eLpNorm f p volume :=
    eLpNorm_comp_measurePreserving (p := p) hf.aestronglyMeasurable hm
  rw [heq]

/-- The genuine L1-kernel/Lp Young bound follows from the audited integral
Minkowski theorem. Pointwise integrability is also proved, not assumed.
No positivity, normalization or smoothness of the datum is required. -/
theorem young_bound [CompleteSpace E] {p : ℝ} (hp : 1 ≤ p) {f : Plane → E}
    (hf : MemLp f (ENNReal.ofReal p) volume) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    (∀ x : Plane, Integrable (fun y : Plane => ρ y • f (x - y)) volume) ∧
      eLpNorm (convolve ρ f) (ENNReal.ofReal p) volume ≤
        eLpNorm ρ 1 volume * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp' : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  refine ⟨integrable_integrand hp' hf hρ hc, ?_⟩
  have hjoint : AEStronglyMeasurable (fun z : Plane × Plane => ρ z.2 • f (z.1 - z.2))
      ((volume : Measure Plane).prod volume) :=
    hρ.continuous.aestronglyMeasurable.convolution_integrand (lsmul ℝ ℝ) hf.aestronglyMeasurable
  have hM := eLpNorm_integral_le_lintegral_eLpNorm (μ := (volume : Measure Plane))
    (ν := (volume : Measure Plane)) hp hjoint
  calc
    _ ≤ ∫⁻ y : Plane, eLpNorm (fun x : Plane => ρ y • f (x - y)) (ENNReal.ofReal p) volume := hM
    _ = _ := by
      simp_rw [eLpNorm_integrand_section hf]
      rw [lintegral_mul_const _ hρ.continuous.measurable.enorm,
        eLpNorm_one_eq_lintegral_enorm]

theorem memLp_convolve [CompleteSpace E] {p : ℝ} (hp : 1 ≤ p) {f : Plane → E}
    (hf : MemLp f (ENNReal.ofReal p) volume) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    MemLp (convolve ρ f) (ENNReal.ofReal p) volume := by
  have hp' : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hρ1 : MemLp ρ 1 volume := hρ.continuous.memLp_of_hasCompactSupport hc
  exact ⟨(contDiff_convolve hp' hf hρ hc).continuous.aestronglyMeasurable,
    ((young_bound hp hf hρ hc).2).trans_lt (ENNReal.mul_lt_top hρ1.eLpNorm_lt_top hf.eLpNorm_lt_top)⟩

theorem norm_convolve_le [CompleteSpace E] {p : ℝ} (hp : 1 ≤ p) {f : Plane → E}
    (hf : MemLp f (ENNReal.ofReal p) volume) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    (eLpNorm (convolve ρ f) (ENNReal.ofReal p) volume).toReal ≤
      (eLpNorm ρ 1 volume).toReal * (eLpNorm f (ENNReal.ofReal p) volume).toReal := by
  have hρ1 : MemLp ρ 1 volume := hρ.continuous.memLp_of_hasCompactSupport hc
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hρ1.eLpNorm_ne_top hf.eLpNorm_ne_top)
    (young_bound hp hf hρ hc).2
  simpa only [ENNReal.toReal_mul] using h

/-- A genuine smooth bounded Lp representative of the actual convolution,
at every finite real p≥1, with the sharp L1-kernel Young coefficient one.
Every pointwise integral, smoothness and finite-norm fact is derived. -/
theorem smooth_bounded_Lp [CompleteSpace E] {p : ℝ} (hp : 1 ≤ p) {f : Plane → E}
    (hf : MemLp f (ENNReal.ofReal p) volume) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    (∀ x : Plane, Integrable (fun y : Plane => ρ y • f (x - y)) volume) ∧
      ContDiff ℝ (⊤ : ℕ∞) (convolve ρ f) ∧
      MemLp (convolve ρ f) (ENNReal.ofReal p) volume ∧
      (eLpNorm (convolve ρ f) (ENNReal.ofReal p) volume).toReal ≤
        (eLpNorm ρ 1 volume).toReal * (eLpNorm f (ENNReal.ofReal p) volume).toReal ∧
      Bornology.IsBounded (Set.range (convolve ρ f)) := by
  have hp' : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  exact ⟨integrable_integrand hp' hf hρ hc, contDiff_convolve hp' hf hρ hc,
    memLp_convolve hp hf hρ hc, norm_convolve_le hp hf hρ hc, bounded_range_convolve hp hf hρ hc⟩

end EulerLean.Euler.CompactConvolutionLp
