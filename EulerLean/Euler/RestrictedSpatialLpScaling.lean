import EulerLean.Euler.SpatialLpScaling

/-!
# Actual restricted L-infinity norms under the manuscript's spatial dilation

Source PDF pp.23--24, (3.11): x=d*y with d>0. The ORIGINAL planar
Lebesgue pushforward has factor d^(-2), including after restriction to
ANY receiving set. A genuine measurable equivalence identifies the raw
extended L-infinity norm on its dilation preimage. The positive finite
measure factor cancels only at infinity, before any real conversion.

Actual MemLp infinity is transported independently and retained with the
real norm formula. No infinite raw norm is silently sent to zero by
toReal. The exact preimage of the ENTIRE receiving union identifies
physical balls of radius d*r with normalized centers d^(-1)*b_i and
radius r. No disjointness, finite index assumption, temporal field jet,
assigned norm, Euler rescaling or flow restart is asserted.
-/

noncomputable section
namespace EulerLean.Euler.RestrictedSpatialLpScaling
open Set MeasureTheory
open scoped ENNReal

theorem map_dilation_restrict {d : ℝ} (hd : 0 < d) (S : Set Plane) :
    Measure.map (fun x : Plane => d • x)
      ((volume : Measure Plane).restrict ((fun x : Plane => d • x) ⁻¹' S)) =
      ENNReal.ofReal ((d^2)⁻¹) • (volume : Measure Plane).restrict S := by
  rw [←(measurableEmbedding_const_smul₀ hd.ne').restrict_map volume S,
    SpatialLpScaling.map_dilation hd,Measure.restrict_smul]

theorem eLpNorm_top_dilation {E : Type*} [NormedAddCommGroup E]
    {d : ℝ} (hd : 0 < d) (S : Set Plane) (F : Plane → E) :
    eLpNorm (fun x : Plane => F (d • x)) ⊤
        ((volume : Measure Plane).restrict ((fun x : Plane => d • x) ⁻¹' S)) =
      eLpNorm F ⊤ ((volume : Measure Plane).restrict S) := by
  have hc : ENNReal.ofReal ((d^2)⁻¹) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr (sq_pos_of_pos hd)))
  change eLpNorm (F ∘ fun x : Plane => d • x) ⊤ _ = _
  rw [←(measurableEmbedding_const_smul₀ hd.ne').eLpNorm_map_measure,
    map_dilation_restrict hd S,eLpNorm_exponent_top,eLpNorm_exponent_top,
    eLpNormEssSup_ennreal_smul_measure hc]

theorem eLpNorm_top_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℝ} (hd : 0 < d) (c : ℝ) (S : Set Plane) (F : Plane → E) :
    eLpNorm (fun x : Plane => c • F (d • x)) ⊤
        ((volume : Measure Plane).restrict ((fun x : Plane => d • x) ⁻¹' S)) =
      ENNReal.ofReal |c| * eLpNorm F ⊤ ((volume : Measure Plane).restrict S) := by
  change eLpNorm (c • (fun x : Plane => F (d • x))) ⊤ _ = _
  rw [eLpNorm_const_smul,eLpNorm_top_dilation hd S F,Real.enorm_eq_ofReal_abs]

theorem memLp_and_real_top_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℝ} (hd : 0 < d) (c : ℝ) (S : Set Plane) {F : Plane → E}
    (hF : MemLp F ⊤ ((volume : Measure Plane).restrict S)) :
    MemLp (fun x : Plane => c • F (d • x)) ⊤
        ((volume : Measure Plane).restrict ((fun x : Plane => d • x) ⁻¹' S)) ∧
      (eLpNorm (fun x : Plane => c • F (d • x)) ⊤
        ((volume : Measure Plane).restrict ((fun x : Plane => d • x) ⁻¹' S))).toReal =
      |c| * (eLpNorm F ⊤ ((volume : Measure Plane).restrict S)).toReal := by
  have hm : MemLp F ⊤ (Measure.map (fun x : Plane => d • x)
      ((volume : Measure Plane).restrict ((fun x : Plane => d • x) ⁻¹' S))) := by
    rw [map_dilation_restrict hd S]
    exact hF.smul_measure ENNReal.ofReal_ne_top
  have hComp := hm.comp_of_map (by fun_prop)
  refine ⟨hComp.const_smul c,?_⟩
  rw [eLpNorm_top_scaled hd c S F,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg c)]

theorem preimage_iUnion_balls {ι : Type*} {d : ℝ} (hd : 0 < d) (b : ι → Plane) (r : ℝ) :
    (fun x : Plane => d • x) ⁻¹' (⋃ i, Metric.ball (b i) (d*r)) =
      ⋃ i, Metric.ball (d⁻¹ • b i) r := by
  ext x
  simp only [mem_preimage,mem_iUnion,Metric.mem_ball,dist_eq_norm]
  apply exists_congr
  intro i
  have he : d • x-b i = d • (x-d⁻¹ • b i) := by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  rw [he,norm_smul,Real.norm_of_nonneg hd.le]
  constructor <;> intro h <;> nlinarith

theorem eLpNorm_top_iUnion_balls_scaled {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℝ} (hd : 0 < d)
    (c : ℝ) (b : ι → Plane) (r : ℝ) (F : Plane → E) :
    eLpNorm (fun x : Plane => c • F (d • x)) ⊤
        ((volume : Measure Plane).restrict (⋃ i, Metric.ball (d⁻¹ • b i) r)) =
      ENNReal.ofReal |c| * eLpNorm F ⊤
        ((volume : Measure Plane).restrict (⋃ i, Metric.ball (b i) (d*r))) := by
  rw [←preimage_iUnion_balls hd b r]
  exact eLpNorm_top_scaled hd c _ F

end EulerLean.Euler.RestrictedSpatialLpScaling
