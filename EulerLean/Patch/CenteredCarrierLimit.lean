import EulerLean.Patch.TransportedCentroidContinuity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Closed moving carriers survive a genuine L1 limit

Convergence in measure and a primary Borel-Cantelli subsequence theorem
derive an actual AE-convergent subsequence from genuine L1 convergence.
Outside the limiting closed ball, convergence of the centers makes every
point eventually lie outside the subsequence carriers. No pointwise or
AE convergence of the given sequence is an input.

For bounded unit-mass densities, the proved quantitative centroid estimate
first makes the actual centers Cauchy. Completeness constructs their limit;
the carrier theorem and a second quantitative comparison identify it with
the genuine limiting first moment. The final statement needs no convergence
or boundedness assumption on the centers, and loses no carrier radius.
-/

noncomputable section
namespace EulerLean.Patch.CenteredCarrierLimit

open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem closed_carrier_of_l1_limit {f : ℕ → Plane → ℝ} {g : Plane → ℝ}
    (hf : ∀ n, Integrable (f n) volume) (hg : Integrable g volume)
    (hL1 : Tendsto (fun n => ∫ x : Plane, ‖f n x - g x‖) atTop (𝓝 0))
    {b : ℕ → Plane} {c : Plane} {R : ℝ} (hb : Tendsto b atTop (𝓝 c))
    (hs : ∀ n, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (b n) R → f n x = 0) :
    ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall c R → g x = 0 := by
  have heq (n : ℕ) : ENNReal.ofReal (∫ x : Plane, ‖f n x - g x‖) = eLpNorm (f n - g) 1 volume := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    exact ofReal_integral_norm_eq_lintegral_enorm ((hf n).sub hg)
  have hEL : Tendsto (fun n => eLpNorm (f n - g) 1 volume) atTop (𝓝 0) := by
    simpa only [Function.comp_def, heq, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hL1
  have hm := tendstoInMeasure_of_tendsto_eLpNorm (by simp : (1 : ℝ≥0∞) ≠ 0)
    (fun n => (hf n).aestronglyMeasurable) hg.aestronglyMeasurable hEL
  obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.mpr hs] with x hx hxs
  intro hout
  have hdist : Tendsto (fun n => dist x (b (ns n))) atTop (𝓝 (dist x c)) :=
    tendsto_const_nhds.dist (hb.comp hns.tendsto_atTop)
  have hgt : R < dist x c := lt_of_not_ge (fun h => hout (Metric.mem_closedBall.mpr h))
  have hzero : ∀ᶠ n in atTop, f (ns n) x = 0 := by
    filter_upwards [hdist.eventually (lt_mem_nhds hgt)] with n hn
    exact hxs (ns n) (fun h => (not_lt_of_ge (Metric.mem_closedBall.mp h)) hn)
  have heqzero : (fun n => f (ns n) x) =ᶠ[atTop] (fun _ => (0 : ℝ)) := hzero
  exact tendsto_nhds_unique hx (tendsto_const_nhds.congr' heqzero.symm)

/-- A convergent sequence of ACTUAL centroids has the actual limiting
centroid as its limit. Bounded density and the proved carrier establish
the limiting first moment before identifying it. -/
theorem centroid_eq_of_l1_limit {f : ℕ → Plane → ℝ} {g : Plane → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hf : ∀ n, Integrable (f n) volume) (hg : Integrable g volume)
    (hfTop : ∀ n, MemLp (f n) ⊤ volume) (hgTop : MemLp g ⊤ volume)
    (hfmass : ∀ n, (∫ x : Plane, f n x) = 1) (hgmass : (∫ x : Plane, g x) = 1)
    (hL1 : Tendsto (fun n => ∫ x : Plane, ‖f n x - g x‖) atTop (𝓝 0))
    {b : Plane} (hb : Tendsto (fun n => ∫ y : Plane, f n y • y) atTop (𝓝 b))
    (hs : ∀ n, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, f n y • y) R → f n x = 0) :
    Integrable (fun x : Plane => g x • x) volume ∧
      (∫ y : Plane, g y • y) = b ∧
      (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (∫ y : Plane, g y • y) R → g x = 0) := by
  have hsg := closed_carrier_of_l1_limit hf hg hL1 hb hs
  have hgFirst : Integrable (fun x : Plane => g x • x) volume :=
    CenteredDensityEstimate.integrable_weighted hgTop hsg continuousOn_id
  let c := ∫ y : Plane, g y • y
  let D := R + ‖b - c‖
  have hD : 0 ≤ D := add_nonneg hR (norm_nonneg _)
  have hRD : R ≤ D := le_add_of_nonneg_right (norm_nonneg _)
  have hsfD (n : ℕ) : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, f n y • y) D → f n x = 0 := by
    filter_upwards [hs n] with x hx
    exact fun hout => hx (fun hin => hout (Metric.closedBall_subset_closedBall hRD hin))
  have hsgD : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall c D → g x = 0 := by
    filter_upwards [hsg] with x hx
    intro hout
    apply hx
    intro hin
    apply hout
    apply Metric.mem_closedBall.mpr
    have hxb : dist x b ≤ R := Metric.mem_closedBall.mp hin
    have htri := dist_triangle x b c
    have hbnd : dist x c ≤ R + dist b c := by linarith
    simpa only [D, dist_eq_norm] using hbnd
  have hsmall : ∀ᶠ n in atTop, (∫ x : Plane, ‖f n x - g x‖) ≤ 1 / 2 :=
    hL1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hbound : ∀ᶠ n in atTop,
      ‖(∫ y : Plane, f n y • y) - c‖ ≤ 2 * D * ∫ x : Plane, ‖f n x - g x‖ := by
    filter_upwards [hsmall] with n hn
    exact TransportedCentroidContinuity.centroid_gap_le_of_small hD (hf n) hg
      (CenteredDensityEstimate.integrable_weighted (hfTop n) (hs n) continuousOn_id)
      hgFirst (hfmass n) hgmass (hsfD n) hsgD hn
  have hlim := hL1.const_mul (2 * D)
  simp only [mul_zero] at hlim
  have hc : Tendsto (fun n => ∫ y : Plane, f n y • y) atTop (𝓝 c) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim
  have heq : c = b := (tendsto_nhds_unique hb hc).symm
  exact ⟨hgFirst, heq, by simpa only [← heq] using hsg⟩

/-- The actual centroids are Cauchy, rather than being assumed to
converge, when unit-mass densities with common own-centroid radii are
genuinely L1 convergent. No uniform pointwise bound is needed. -/
theorem cauchySeq_centroids_of_l1_limit {f : ℕ → Plane → ℝ} {g : Plane → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hf : ∀ n, Integrable (f n) volume) (hg : Integrable g volume)
    (hfTop : ∀ n, MemLp (f n) ⊤ volume)
    (hfmass : ∀ n, (∫ x : Plane, f n x) = 1)
    (hL1 : Tendsto (fun n => ∫ x : Plane, ‖f n x - g x‖) atTop (𝓝 0))
    (hs : ∀ n, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, f n y • y) R → f n x = 0) :
    CauchySeq (fun n => ∫ y : Plane, f n y • y) := by
  have hfirst (n : ℕ) : Integrable (fun x : Plane => f n x • x) volume :=
    CenteredDensityEstimate.integrable_weighted (hfTop n) (hs n) continuousOn_id
  have htriangle (n m : ℕ) : (∫ x : Plane, ‖f n x - f m x‖) ≤
      (∫ x : Plane, ‖f n x - g x‖) + ∫ x : Plane, ‖f m x - g x‖ := by
    have hi := integral_mono ((hf n).sub (hf m)).norm
      (((hf n).sub hg).norm.add ((hf m).sub hg).norm) (fun x => show
        ‖f n x - f m x‖ ≤ ‖f n x - g x‖ + ‖f m x - g x‖ from by
          calc
            _ = ‖(f n x - g x) - (f m x - g x)‖ := by congr 1; ring
            _ ≤ _ := norm_sub_le _ _)
    have heq := integral_add ((hf n).sub hg).norm ((hf m).sub hg).norm
    exact hi.trans_eq heq
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let δ := min (1 / 4 : ℝ) (ε / (4 * (R + 1)))
  have hden : 0 < 4 * (R + 1) := by positivity
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε hden)
  have hδsmall : δ ≤ 1 / 4 := min_le_left _ _
  have hδbound : 4 * (R + 1) * δ ≤ ε := by
    have h := (le_div_iff₀ hden).mp (min_le_right (1 / 4 : ℝ) (ε / (4 * (R + 1))))
    simpa only [mul_comm, δ] using h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hL1.eventually (gt_mem_nhds hδ))
  refine ⟨N, ?_⟩
  intro n hn m hm
  have hnδ := hN n hn
  have hmδ := hN m hm
  have hnm : (∫ x : Plane, ‖f n x - f m x‖) ≤ 2 * δ := by
    have h := htriangle n m
    linarith
  have hsmall : (∫ x : Plane, ‖f n x - f m x‖) ≤ 1 / 2 := by linarith
  have hgap := TransportedCentroidContinuity.centroid_gap_le_of_small hR (hf n) (hf m)
    (hfirst n) (hfirst m) (hfmass n) (hfmass m) (hs n) (hs m) hsmall
  rw [dist_eq_norm]
  have hb := hgap.trans (mul_le_mul_of_nonneg_left hnm (by positivity : 0 ≤ 2 * R))
  nlinarith

/-- The L1 limit has the limiting ACTUAL centroid and the SAME closed
own-centroid carrier, with no center-limit hypothesis. All first moments
are genuine; positivity is not needed beyond the explicit mass-one data. -/
theorem centroid_and_carrier_of_l1_limit {f : ℕ → Plane → ℝ} {g : Plane → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hf : ∀ n, Integrable (f n) volume) (hg : Integrable g volume)
    (hfTop : ∀ n, MemLp (f n) ⊤ volume) (hgTop : MemLp g ⊤ volume)
    (hfmass : ∀ n, (∫ x : Plane, f n x) = 1) (hgmass : (∫ x : Plane, g x) = 1)
    (hL1 : Tendsto (fun n => ∫ x : Plane, ‖f n x - g x‖) atTop (𝓝 0))
    (hs : ∀ n, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, f n y • y) R → f n x = 0) :
    Integrable (fun x : Plane => g x • x) volume ∧
      Tendsto (fun n => ∫ y : Plane, f n y • y) atTop (𝓝 (∫ y : Plane, g y • y)) ∧
      (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (∫ y : Plane, g y • y) R → g x = 0) := by
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_centroids_of_l1_limit hR hf hg hfTop hfmass hL1 hs)
  obtain ⟨hfirst, heq, hcarrier⟩ := centroid_eq_of_l1_limit hR hf hg hfTop hgTop hfmass hgmass hL1 hb hs
  exact ⟨hfirst, by simpa only [← heq] using hb, hcarrier⟩

end EulerLean.Patch.CenteredCarrierLimit
