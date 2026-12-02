import EulerLean.Patch.PairVariance
import EulerLean.Patch.LogDeficitTail
import EulerLean.Patch.LogVarianceScalar

/-!
# The actual source variance/deficit estimate with a vanishing coefficient

Source: Section 7.1, PDF pp.75--76. The physical pair second moment equals
twice the actual centroid variance. The proved scalar chord inequality and
the proved log-tail deficit bound imply the sharper coefficient 2R^2/log(R/η),
and hence the source's conservative coefficient 4R^2/log(R/η). Boundedness,
integrability, centering and deficit nonnegativity are all derived. No
variance, concentration, rearrangement or finite-energy oracle occurs.
-/

noncomputable section
namespace EulerLean.Patch.VarianceDeficit

open Set Filter MeasureTheory CorrectedEnergyStatic PairVariance LogDeficitTail
open scoped ENNReal Topology

/-- The sharp direct consequence of the actual pair identity and source scalar
estimate. Exact disk height and source support about the ACTUAL centroid. -/
theorem variance_le_sharp {η R : ℝ} (hη : 0 < η) (hηR : η < R) {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume)
    (h0 : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x)
    (hM : ∀ᵐ x ∂(volume : Measure Plane), μ x ≤ (Real.pi * η ^ 2)⁻¹)
    (hmass : (∫ x : Plane, μ x) = 1)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (center μ) R → μ x = 0) :
    Integrable (fun x : Plane => μ x * ‖x - center μ‖ ^ 2) volume ∧
      variance μ ≤ 2 * η ^ 2 + (2 * R ^ 2 / Real.log (R / η)) * deficit η μ := by
  have hTop : MemLp μ ⊤ volume := memLp_top_of_bound h1.aestronglyMeasurable
    ((Real.pi * η ^ 2)⁻¹) ((h0.and hM).mono fun x hx => by
      simpa only [Real.norm_of_nonneg hx.1] using hx.2)
  have hsC : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (center μ) R → μ x = 0 := by
    filter_upwards [hs] with x hx
    exact fun hn => hx (fun h => hn (Metric.ball_subset_closedBall h))
  obtain ⟨_, hI, hPair, hPairId⟩ := pair_variance_identity hTop hmass hsC
  have hsO := LogarithmicTaylor.ae_support_origin hs
  obtain ⟨hLog, hTail⟩ := logTail_le_deficit hη h1 h0 hM hmass hsO
  have hlog : 0 < Real.log (R / η) := Real.log_pos ((one_lt_div hη).mpr hηR)
  let C := 4 * R ^ 2 / Real.log (R / η)
  have hC : 0 ≤ C := div_nonneg (by positivity) hlog.le
  have hμ := memLp_one_iff_integrable.mp h1
  have hProd := hμ.mul_prod hμ
  have hRHS := (hProd.const_mul (4 * η ^ 2)).add (hLog.const_mul C)
  have hp : ∀ᵐ q : Plane × Plane ∂(volume.prod volume), pairSquaredDensity μ q ≤
      (4 * η ^ 2) * (μ q.1 * μ q.2) + C * logTailDensity μ (2 * η) q := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
      Measure.quasiMeasurePreserving_snd.ae hs, DistanceDistribution.ae_pair_nonneg h0]
      with q hx hy hsign
    by_cases hz : μ q.1 * μ q.2 = 0
    · simp only [pairSquaredDensity, logTailDensity, hz, zero_mul, mul_zero, add_zero, le_refl]
    · have hxin : q.1 ∈ Metric.ball (center μ) R := by_contra fun hn => hz (by rw [hx hn, zero_mul])
      have hyin : q.2 ∈ Metric.ball (center μ) R := by_contra fun hn => hz (by rw [hy hn, mul_zero])
      have hxy : ‖q.1 - q.2‖ ≤ 2 * R := by
        have ht : ‖q.1 - q.2‖ ≤ ‖q.1 - center μ‖ + ‖q.2 - center μ‖ := by
          calc
            _ = ‖(q.1 - center μ) - (q.2 - center μ)‖ := by
              apply congrArg (fun z : Plane => ‖z‖)
              abel
            _ ≤ _ := norm_sub_le _ _
        have hxx := Metric.mem_ball.mp hxin
        have hyy := Metric.mem_ball.mp hyin
        rw [dist_eq_norm] at hxx hyy
        linarith
      have hb := mul_le_mul_of_nonneg_left
        (LogVarianceScalar.radius_sq_le_log_plus hη hηR (norm_nonneg _) hxy) hsign
      exact hb.trans_eq (by dsimp [pairSquaredDensity, logTailDensity, logPlus, C]; ring)
  have hInt := integral_mono_ae hPair hRHS hp
  have hAdd := integral_add (hProd.const_mul (4 * η ^ 2)) (hLog.const_mul C)
  dsimp only [Pi.add_apply] at hInt hAdd
  rw [hAdd, integral_const_mul, integral_const_mul, integral_prod_mul μ μ,
    hmass, one_mul, mul_one, hPairId] at hInt
  have hTailC : C * (∫ q : Plane × Plane, logTailDensity μ (2 * η) q ∂(volume.prod volume)) ≤
      C * deficit η μ := mul_le_mul_of_nonneg_left hTail hC
  refine ⟨hI, ?_⟩
  calc
    variance μ ≤ 2 * η ^ 2 + (C / 2) * deficit η μ := by linarith
    _ = _ := by dsimp [C]; ring

/-- The coefficient displayed in the paper follows from the sharper estimate
and the ACTUAL proved deficit sign; no nonnegativity premise is added. -/
theorem variance_le_source {η R : ℝ} (hη : 0 < η) (hηR : η < R) {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume)
    (h0 : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x)
    (hM : ∀ᵐ x ∂(volume : Measure Plane), μ x ≤ (Real.pi * η ^ 2)⁻¹)
    (hmass : (∫ x : Plane, μ x) = 1)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (center μ) R → μ x = 0) :
    variance μ ≤ 2 * η ^ 2 + (4 * R ^ 2 / Real.log (R / η)) * deficit η μ := by
  have hb := (variance_le_sharp hη hηR h1 h0 hM hmass hs).2
  have hd : 0 ≤ deficit η μ :=
    BallRearrangement.deficit_nonneg hη h1 h0 hM hmass (LogarithmicTaylor.ae_support_origin hs)
  have hc : 0 ≤ 2 * R ^ 2 / Real.log (R / η) :=
    div_nonneg (by positivity) (Real.log_pos ((one_lt_div hη).mpr hηR)).le
  have hm := mul_nonneg hc hd
  have he : 4 * R ^ 2 / Real.log (R / η) = 2 * (2 * R ^ 2 / Real.log (R / η)) := by ring
  rw [he]
  linarith

/-- Finite-component source summation, with the component count explicit. -/
theorem sum_variance_le_sharp {ι : Type*} [Fintype ι] {η R : ℝ}
    (hη : 0 < η) (hηR : η < R) (μ : ι → Plane → ℝ)
    (h1 : ∀ i, MemLp (μ i) 1 volume)
    (h0 : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i x)
    (hM : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (hmass : ∀ i, (∫ x : Plane, μ i x) = 1)
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (center (μ i)) R → μ i x = 0) :
    (∑ i, variance (μ i)) ≤ (Fintype.card ι : ℝ) * (2 * η ^ 2) +
      (2 * R ^ 2 / Real.log (R / η)) * ∑ i, deficit η (μ i) := by
  have h := Finset.sum_le_sum (fun i (_hi : i ∈ Finset.univ) =>
    (variance_le_sharp hη hηR (h1 i) (h0 i) (hM i) (hmass i) (hs i)).2)
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] using h

/-- The literal finite-family source bound with the conservative coefficient. -/
theorem sum_variance_le_source {ι : Type*} [Fintype ι] {η R : ℝ}
    (hη : 0 < η) (hηR : η < R) (μ : ι → Plane → ℝ)
    (h1 : ∀ i, MemLp (μ i) 1 volume)
    (h0 : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i x)
    (hM : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (hmass : ∀ i, (∫ x : Plane, μ i x) = 1)
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (center (μ i)) R → μ i x = 0) :
    (∑ i, variance (μ i)) ≤ (Fintype.card ι : ℝ) * (2 * η ^ 2) +
      (4 * R ^ 2 / Real.log (R / η)) * ∑ i, deficit η (μ i) := by
  have h := Finset.sum_le_sum (fun i (_hi : i ∈ Finset.univ) =>
    variance_le_source hη hηR (h1 i) (h0 i) (hM i) (hmass i) (hs i))
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] using h

/-- The paper's conservative coefficient really tends to zero as η↓0,
with the fixed positive support radius chosen before η. -/
theorem tendsto_source_coefficient_zero {R : ℝ} (hR : 0 < R) :
    Tendsto (fun η : ℝ => 4 * R ^ 2 / Real.log (R / η)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hratio : Tendsto (fun η : ℝ => R / η) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [div_eq_mul_inv] using
      (Filter.Tendsto.const_mul_atTop hR
        (tendsto_inv_nhdsGT_zero : Tendsto (fun η : ℝ => η⁻¹) (𝓝[>] (0 : ℝ)) atTop))
  exact (Real.tendsto_log_atTop.comp hratio).const_div_atTop (4 * R ^ 2)

end EulerLean.Patch.VarianceDeficit
