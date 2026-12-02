import EulerLean.Euler.SmoothL1L2Approximation
import EulerLean.Euler.MeasurePreservingLimit

/-!
# Genuine weak type (1,1) on arbitrary real L1 intersection L2

One actual smooth compact sequence converges to the same datum in BOTH
L1 and L2. The fixed bounded L2 operator therefore converges in L2, and a
primary genuine subsequence converges a.e. Its L1 masses converge from the
actual L1 quotient-norm convergence.

Fatou for indicators of OPEN target sets is proved before the application,
using genuine a.e. convergence. The final application constructs that
convergence and requires neither finite-plane measure nor measure
preservation nor limit integrability. Since the threshold level set is
STRICT, the SAME threshold and SAME universal weak constant pass to the
limit. The final hypotheses contain no approximation sequence or pointwise
representative identity.

The final theorem applies to arbitrary genuine real L1/L2 data, with no
compact support or height hypothesis. Its output is the concrete real L2
physical-gradient operator. General-q interpolation, rough canonical
physical-gradient identification and L3 pressure remain separate.
-/

noncomputable section
namespace EulerLean.Euler.CalderonZygmundWeakOneExtension
open Set Filter MeasureTheory Measure Function
open scoped ENNReal Topology

theorem measure_open_preimage_le_liminf {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E] {μ : Measure α}
    {f : α → E} {fn : ℕ → α → E} (hf : Measurable f) (hfn : ∀ n, Measurable (fn n))
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => fn n x) atTop (𝓝 (f x)))
    {U : Set E} (hU : IsOpen U) :
    μ (f ⁻¹' U) ≤ liminf (fun n => μ (fn n ⁻¹' U)) atTop := by
  let F : ℕ → α → ℝ≥0∞ := fun n => (fn n ⁻¹' U).indicator 1
  have hF (n : ℕ) : Measurable (F n) := measurable_const.indicator (hU.measurableSet.preimage (hfn n))
  have hb : ∀ᵐ x ∂μ, (f ⁻¹' U).indicator (1 : α → ℝ≥0∞) x ≤ liminf (fun n => F n x) atTop := by
    filter_upwards [hlim] with x hx
    by_cases hfx : f x ∈ U
    · rw [indicator_of_mem (show x ∈ f ⁻¹' U from hfx)]
      apply le_liminf_of_le (by isBoundedDefault)
      filter_upwards [hx.eventually (hU.mem_nhds hfx)] with n hn
      change (1 : ℝ≥0∞) ≤ (fn n ⁻¹' U).indicator 1 x
      rw [indicator_of_mem (show x ∈ fn n ⁻¹' U from hn)]
      exact le_rfl
    · simp [hfx]
  calc
    _ = ∫⁻ x, (f ⁻¹' U).indicator (1 : α → ℝ≥0∞) x ∂μ :=
      (lintegral_indicator_one (hU.measurableSet.preimage hf)).symm
    _ ≤ ∫⁻ x, liminf (fun n => F n x) atTop ∂μ := lintegral_mono_ae hb
    _ ≤ liminf (fun n => ∫⁻ x, F n x ∂μ) atTop := lintegral_liminf_le hF
    _ = _ := by simp only [F, lintegral_indicator_one (hU.measurableSet.preimage (hfn _))]

theorem weak_one {f : Plane → ℝ} (hf1 : MemLp f 1 volume) (hf2 : MemLp f 2 volume)
    {α : ℝ} (hα : 0 < α) :
    volume {x : Plane | α < ‖(RieszGradientL2.applyFunction hf2 : Plane → Plane →L[ℝ] Plane) x‖} ≤
      ENNReal.ofReal (CalderonZygmundWeakOne.weakConstant * (∫ x : Plane, ‖f x‖) / α) := by
  obtain ⟨g, hg1, hg2, hgs, hgc, hlim1, hlim2⟩ := SmoothL1L2Approximation.exists_smooth_sequence hf1 hf2
  have hT := (RieszGradientL2.operator.continuous.tendsto (hf2.toLp f)).comp hlim2
  obtain ⟨ns, hns, hnsAE⟩ := (tendstoInMeasure_of_tendsto_Lp hT).exists_seq_tendsto_ae
  let F : Plane → Plane →L[ℝ] Plane := RieszGradientL2.applyFunction hf2
  let Fn (n : ℕ) : Plane → Plane →L[ℝ] Plane := RieszGradientL2.applyFunction (hg2 n)
  let U : Set (Plane →L[ℝ] Plane) := {v | α < ‖v‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hF : Measurable F := (Lp.stronglyMeasurable (RieszGradientL2.applyFunction hf2)).measurable
  have hFn (n : ℕ) : Measurable (Fn n) :=
    (Lp.stronglyMeasurable (RieszGradientL2.applyFunction (hg2 n))).measurable
  have hFatou := measure_open_preimage_le_liminf hF (fun n => hFn (ns n)) hnsAE hU
  change volume {x : Plane | α < ‖F x‖} ≤ liminf
    (fun n => volume {x : Plane | α < ‖Fn (ns n) x‖}) atTop at hFatou
  have hm (n : ℕ) : ‖(hg1 n).toLp (g n)‖ = ∫ x : Plane, ‖g n x‖ := by
    rw [Lp.norm_toLp]
    exact (integral_norm_vorticity_eq_eLpNorm_one_toReal (hg1 n)).symm
  have hm0 : ‖hf1.toLp f‖ = ∫ x : Plane, ‖f x‖ := by
    rw [Lp.norm_toLp]
    exact (integral_norm_vorticity_eq_eLpNorm_one_toReal hf1).symm
  have hMass : Tendsto (fun n => ∫ x : Plane, ‖g n x‖) atTop (𝓝 (∫ x : Plane, ‖f x‖)) := by
    simpa only [hm, hm0] using hlim1.norm
  have hBoundLimit : Tendsto (fun n => ENNReal.ofReal
      (CalderonZygmundWeakOne.weakConstant * (∫ x : Plane, ‖g (ns n) x‖) / α)) atTop
      (𝓝 (ENNReal.ofReal (CalderonZygmundWeakOne.weakConstant * (∫ x : Plane, ‖f x‖) / α))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((hMass.comp hns.tendsto_atTop).const_mul CalderonZygmundWeakOne.weakConstant).div_const α)
  have hb (n : ℕ) : volume {x : Plane | α < ‖Fn (ns n) x‖} ≤
      ENNReal.ofReal (CalderonZygmundWeakOne.weakConstant * (∫ x : Plane, ‖g (ns n) x‖) / α) :=
    CalderonZygmundWeakOne.smooth_compact_weak_one (hgs (ns n)) (hgc (ns n)) hα
  exact hFatou.trans ((liminf_le_liminf (Eventually.of_forall hb)).trans_eq hBoundLimit.liminf_eq)

theorem weak_one_of_integrable {f : Plane → ℝ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    {α : ℝ} (hα : 0 < α) :
    volume {x : Plane | α < ‖(RieszGradientL2.applyFunction hf2 : Plane → Plane →L[ℝ] Plane) x‖} ≤
      ENNReal.ofReal (CalderonZygmundWeakOne.weakConstant * (∫ x : Plane, ‖f x‖) / α) :=
  weak_one (memLp_one_iff_integrable.mpr hf1) hf2 hα

end EulerLean.Euler.CalderonZygmundWeakOneExtension
