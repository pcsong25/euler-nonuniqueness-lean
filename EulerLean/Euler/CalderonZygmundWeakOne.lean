import EulerLean.Euler.CalderonZygmundBadExterior
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Actual weak type (1,1) for the compact physical-gradient core

The universal constant is `44*pi + 3072*pi^2`. Only an actual continuous
compact scalar source and a positive threshold are required. The finite
stopping decomposition is CONSTRUCTED; its true good/bad bounds and finite
expanded cover feed the actual real L2 operator. Native Lp/CLM linearity
and actual pointwise source decomposition identify the output split a.e.

Quantitative Markov is first proved for raw ENNReal measures and genuine
integrals, before any totalized real measure could be used. In particular
zero source mass is handled without dividing by that mass. The good term
uses the actual 8*pi L2 bound and its genuine square integral. The bad term
uses the proved 20*pi exterior L1 estimate; the actual expanded cover is
finite and has the proved 4*pi volume bound.

The smooth corollary and origin-inclusive smooth physical-gradient equality
transfer this to the ACTUAL `fderiv (canonicalVelocity f)`, without a
principal-value replacement. Arbitrary rough L1/L2 extension, interpolation,
general-q/linear-q estimates, rough canonical-gradient identification and
L3 pressure remain separate obligations.
-/

noncomputable section
namespace EulerLean.Euler.CalderonZygmundWeakOne
open Set Filter MeasureTheory Measure Metric
open CalderonZygmundStopping CalderonZygmundDecomposition CalderonZygmundBadExterior
open scoped ENNReal Topology

theorem measure_ge_le_integral_div {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x) {a : ℝ} (ha : 0 < a) :
    μ {x | a ≤ f x} ≤ ENNReal.ofReal ((∫ x, f x ∂μ) / a) := by
  have hm := mul_meas_ge_le_lintegral₀ hf.aemeasurable.ennreal_ofReal (ENNReal.ofReal a)
  have he : {x | ENNReal.ofReal a ≤ ENNReal.ofReal (f x)} = {x | a ≤ f x} := by
    ext x
    exact ENNReal.ofReal_le_ofReal_iff (hn x)
  rw [he, ← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hn)] at hm
  rw [ENNReal.ofReal_div_of_pos ha]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ha).ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
  simpa only [mul_comm] using hm

theorem measure_norm_ge_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf : Integrable f μ) {a : ℝ} (ha : 0 < a) :
    μ {x | a ≤ ‖f x‖} ≤ ENNReal.ofReal ((∫ x, ‖f x‖ ∂μ) / a) :=
  measure_ge_le_integral_div hf.norm (fun _ => norm_nonneg _) ha

theorem measure_norm_ge_le_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf : Integrable (fun x => ‖f x‖ ^ 2) μ)
    {a : ℝ} (ha : 0 < a) :
    μ {x | a ≤ ‖f x‖} ≤ ENNReal.ofReal ((∫ x, ‖f x‖ ^ 2 ∂μ) / a ^ 2) := by
  have h := measure_ge_le_integral_div hf (fun _ => sq_nonneg _) (sq_pos_of_pos ha)
  have he : {x | a ^ 2 ≤ ‖f x‖ ^ 2} = {x | a ≤ ‖f x‖} := by
    ext x
    exact sq_le_sq₀ ha.le (norm_nonneg _)
  rwa [he] at h

theorem integral_norm_sq_eq_norm_two_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal ^ 2 := by
  have hf' : MemLp f (ENNReal.ofReal 2) μ := by simpa only [ENNReal.ofReal_ofNat] using hf
  have he := eLpNorm_toReal_eq_integral_rpow (s := 2) (by norm_num) hf'
  simp only [ENNReal.ofReal_ofNat, Real.rpow_two] at he
  rw [he, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg (fun x => sq_nonneg ‖f x‖))]
  norm_num

theorem integral_norm_sq_operator_le {f : Plane → ℝ} (hf : MemLp f 2 volume) :
    Integrable (fun x : Plane => ‖(RieszGradientL2.applyFunction hf : Plane → Plane →L[ℝ] Plane) x‖ ^ 2) volume ∧
      (∫ x : Plane, ‖(RieszGradientL2.applyFunction hf : Plane → Plane →L[ℝ] Plane) x‖ ^ 2) ≤
        (8 * Real.pi) ^ 2 * ∫ x : Plane, ‖f x‖ ^ 2 := by
  have hT := RieszGradientL2.memLp_applyFunction hf
  refine ⟨(memLp_two_iff_integrable_sq_norm hT.aestronglyMeasurable).mp hT, ?_⟩
  rw [integral_norm_sq_eq_norm_two_sq hT, ← Lp.norm_def,
    integral_norm_sq_eq_norm_two_sq hf]
  exact (pow_le_pow_left₀ (norm_nonneg _) (RieszGradientL2.norm_applyFunction_le hf) 2).trans_eq (mul_pow _ _ _)

theorem output_decomposition {f : Plane → ℝ} (hf : MemLp f 2 volume) {I : Cube}
    (π : BoxIntegral.Prepartition I) (hg : MemLp (good f π) 2 volume) :
    (RieszGradientL2.applyFunction hf : Plane → Plane →L[ℝ] Plane) =ᵐ[volume]
      fun x => (RieszGradientL2.applyFunction hg : Plane → Plane →L[ℝ] Plane) x +
        (RieszGradientL2.applyFunction (memLp_totalBad hf π) : Plane → Plane →L[ℝ] Plane) x := by
  let hb := memLp_totalBad hf π
  have hc : hf.toLp f = hg.toLp (good f π) + hb.toLp (totalBad f π) := by
    apply Lp.ext
    filter_upwards [hf.coeFn_toLp, Lp.coeFn_add (hg.toLp (good f π)) (hb.toLp (totalBad f π)),
      hg.coeFn_toLp, hb.coeFn_toLp] with x hx ha hgx hbx
    simp only [Pi.add_apply] at ha
    rw [hx, ha, hgx, hbx]
    exact (sub_add_cancel (f x) (totalBad f π x)).symm
  change (RieszGradientL2.operator (hf.toLp f) : Plane → Plane →L[ℝ] Plane) =ᵐ[volume] _
  rw [hc, _root_.map_add]
  exact Lp.coeFn_add _ _

def weakConstant : ℝ := 44 * Real.pi + 3072 * Real.pi ^ 2

theorem continuous_compact_weak_one {f : Plane → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {α : ℝ} (hα : 0 < α) :
    volume {x : Plane | α < ‖(RieszGradientL2.applyFunction
      (hf.memLp_of_hasCompactSupport hc : MemLp f 2 volume) : Plane → Plane →L[ℝ] Plane) x‖} ≤
        ENNReal.ofReal (weakConstant * (∫ x : Plane, ‖f x‖) / α) := by
  let hf2 : MemLp f 2 volume := hf.memLp_of_hasCompactSupport hc
  let M : ℝ := ∫ x : Plane, ‖f x‖
  have hM : 0 ≤ M := integral_nonneg fun x => norm_nonneg _
  have hf1 : Integrable f volume := hf.integrable_of_hasCompactSupport hc
  obtain ⟨I, π, _, hCube, hvol, _, _, _, hg2, _, hgsq, _, _, _⟩ := exists_decomposition hf hc hα
  let F := RieszGradientL2.applyFunction hf2
  let G := RieszGradientL2.applyFunction hg2
  let B := RieszGradientL2.applyFunction (memLp_totalBad hf2 π)
  let E := expandedCover π
  have hE : MeasurableSet E := MeasurableSet.biUnion π.boxes.countable_toSet
    (fun J _ => isClosed_closedBall.measurableSet)
  have hvol' : (∑ J ∈ π.boxes, volumeReal J) ≤ M / α := by
    simpa only [planeCube_volume] using hvol
  have hEC : volume E ≤ ENNReal.ofReal ((4 * Real.pi) * M / α) := by
    rw [← ENNReal.ofReal_toReal (measure_expandedCover_lt_top π).ne]
    apply ENNReal.ofReal_le_ofReal
    exact (measureReal_expandedCover_le π hCube).trans
      ((mul_le_mul_of_nonneg_left hvol' (by positivity)).trans_eq (by ring))
  have hGsq := integral_norm_sq_operator_le hg2
  have hGS : (∫ x : Plane, ‖G x‖ ^ 2) ≤ (8 * Real.pi) ^ 2 * (12 * α * M) :=
    hGsq.2.trans (mul_le_mul_of_nonneg_left hgsq (sq_nonneg _))
  have hGC : volume {x : Plane | α / 2 ≤ ‖G x‖} ≤
      ENNReal.ofReal ((3072 * Real.pi ^ 2) * M / α) := by
    apply (measure_norm_ge_le_sq hGsq.1 (half_pos hα)).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ((8 * Real.pi) ^ 2 * (12 * α * M)) / (α / 2) ^ 2 :=
        div_le_div_of_nonneg_right hGS (sq_nonneg _)
      _ = _ := by field_simp [hα.ne']; ring
  have hB := totalBad_exterior hf1 hf2 π hCube
  have hBC : volume (Eᶜ ∩ {x : Plane | α / 2 ≤ ‖B x‖}) ≤
      ENNReal.ofReal ((40 * Real.pi) * M / α) := by
    have hm := measure_norm_ge_le hB.1 (half_pos hα)
    rw [Measure.restrict_apply' hE.compl, inter_comm] at hm
    apply hm.trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ((20 * Real.pi) * M) / (α / 2) := div_le_div_of_nonneg_right hB.2 (half_pos hα).le
      _ = _ := by field_simp; ring
  have hs : ∀ᵐ x : Plane ∂volume, α < ‖F x‖ →
      x ∈ E ∪ ({x : Plane | α / 2 ≤ ‖G x‖} ∪ (Eᶜ ∩ {x : Plane | α / 2 ≤ ‖B x‖})) := by
    filter_upwards [output_decomposition hf2 π hg2] with x hx
    intro hxF
    by_cases hxE : x ∈ E
    · exact Or.inl hxE
    · refine Or.inr ?_
      by_cases hxG : α / 2 ≤ ‖G x‖
      · exact Or.inl hxG
      · refine Or.inr ⟨hxE, ?_⟩
        change α / 2 ≤ ‖B x‖
        have hglt : ‖G x‖ < α / 2 := lt_of_not_ge hxG
        have ht : ‖F x‖ ≤ ‖G x‖ + ‖B x‖ := by rw [hx]; exact norm_add_le _ _
        linarith only [hxF, hglt, ht]
  calc
    _ ≤ volume (E ∪ ({x : Plane | α / 2 ≤ ‖G x‖} ∪ (Eᶜ ∩ {x : Plane | α / 2 ≤ ‖B x‖}))) :=
      measure_mono_ae hs
    _ ≤ volume E + (volume {x : Plane | α / 2 ≤ ‖G x‖} +
        volume (Eᶜ ∩ {x : Plane | α / 2 ≤ ‖B x‖})) :=
      (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ ≤ ENNReal.ofReal ((4 * Real.pi) * M / α) +
        (ENNReal.ofReal ((3072 * Real.pi ^ 2) * M / α) + ENNReal.ofReal ((40 * Real.pi) * M / α)) :=
      add_le_add hEC (add_le_add hGC hBC)
    _ = ENNReal.ofReal (weakConstant * M / α) := by
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ (3072 * Real.pi ^ 2) * M / α)
        (by positivity : 0 ≤ (40 * Real.pi) * M / α),
        ← ENNReal.ofReal_add (by positivity : 0 ≤ (4 * Real.pi) * M / α) (by positivity)]
      congr 1
      unfold weakConstant
      ring

theorem weakConstant_pos : 0 < weakConstant := by unfold weakConstant; positivity

theorem smooth_compact_weak_one {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) {α : ℝ} (hα : 0 < α) :
    volume {x : Plane | α < ‖(RieszGradientL2.applyFunction
      (hf.continuous.memLp_of_hasCompactSupport hc : MemLp f 2 volume) : Plane → Plane →L[ℝ] Plane) x‖} ≤
        ENNReal.ofReal (weakConstant * (∫ x : Plane, ‖f x‖) / α) :=
  continuous_compact_weak_one hf.continuous hc hα

theorem smooth_physical_gradient_weak_one {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) {α : ℝ} (hα : 0 < α) :
    volume {x : Plane | α < ‖fderiv ℝ (canonicalVelocity f) x‖} ≤
      ENNReal.ofReal (weakConstant * (∫ x : Plane, ‖f x‖) / α) := by
  have he : {x : Plane | α < ‖(RieszGradientL2.applyFunction
      (hf.continuous.memLp_of_hasCompactSupport hc : MemLp f 2 volume) : Plane → Plane →L[ℝ] Plane) x‖} =ᵐ[volume]
      {x : Plane | α < ‖fderiv ℝ (canonicalVelocity f) x‖} := by
    filter_upwards [RieszGradientL2.applyFunction_smooth_ae hf hc] with x hx
    change (α < ‖(RieszGradientL2.applyFunction
      (hf.continuous.memLp_of_hasCompactSupport hc : MemLp f 2 volume) : Plane → Plane →L[ℝ] Plane) x‖) =
        (α < ‖fderiv ℝ (canonicalVelocity f) x‖)
    rw [hx]
  rw [← measure_congr he]
  exact smooth_compact_weak_one hf hc hα

end EulerLean.Euler.CalderonZygmundWeakOne
