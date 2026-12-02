import EulerLean.Euler.FlowPathCosts
import EulerLean.Foundation.LogDistanceAC

/-!
# Actual integrated logarithmic trajectory estimate

Source PDF p.66. Actual joint weak-Jacobian data construct the common Sobolev
density and derive its finite-ball path costs through individual measure
preservation. Genuine AC paths, their actual a.e. ODE jets, and the same initial
position supply the scalar logarithmic inequality. Genuine joint L1 precedes
every Fubini exchange and every integral comparison.

The drift error is required only on an actual common trajectory ball. No global
error L1 assumption is made. The theorem proves endpoint logarithmic L1 and the
bound at EVERY closed endpoint, after constructing ONE conull set of labels
before all endpoints. Its constant is 64*volume(ball)^(1-1/q)*Cq; there is no
terminal-time factor. Arbitrary a<=b, including the degenerate interval, is allowed.

Actual AC/ODE and individual MP map hypotheses remain legitimate analytic inputs;
no flow existence, inverse identification or uniform inverse convergence is
asserted. The maps here are genuinely jointly measurable on the whole time-plane
product; adapting interval-subtype flow representatives by a proved measurable
extension is separate. The actual velocity need only have an Lp slice with p>=1
(possibly infinity), and the genuine Jacobian norm has a true time-L1 integral.
-/

noncomputable section
namespace EulerLean.Euler.LogarithmicFlowEstimate
open Set Filter MeasureTheory Measure Metric
open scoped ENNReal Topology

/-- Actual weak-Jacobian and MP hypotheses discharge the complete logarithmic cost.
The drift error is required only on the genuine common trajectory ball. -/
theorem integral_log_le {u v : ℝ → Plane → Plane}
    {J : ℝ → Plane → Plane →L[ℝ] Plane} {X Y : ℝ → Plane → Plane}
    {a b δ R S : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {q : ℝ} (hq : 1 < q)
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc a b)).prod volume))
    (hJm : AEStronglyMeasurable (Function.uncurry J)
      (((volume : Measure ℝ).restrict (Icc a b)).prod volume))
    (hweak : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc a b)),
      CanonicalWeakGradient.IsWeakJacobian (u t) (J t))
    (hup : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc a b)), MemLp (u t) p volume)
    (hJq : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc a b)),
      MemLp (J t) (ENNReal.ofReal q) volume)
    (hJNI : Integrable (fun t ↦ (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal)
      ((volume : Measure ℝ).restrict (Icc a b)))
    (hXm : Measurable (Function.uncurry X)) (hYm : Measurable (Function.uncurry Y))
    (hX : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc a b)), MeasurePreserving (X t) volume volume)
    (hY : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc a b)), MeasurePreserving (Y t) volume volume)
    (hpaths : ∀ᵐ z : Plane, AbsolutelyContinuousOnInterval (fun t ↦ X t z) a b ∧
      AbsolutelyContinuousOnInterval (fun t ↦ Y t z) a b ∧ X a z = Y a z ∧
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
        HasDerivAt (fun s ↦ X s z) (u t (X t z)) t ∧
          HasDerivAt (fun s ↦ Y s z) (v t (Y t z)) t)
    (hlocal : Integrable (fun z : ℝ × Plane ↦ ‖u z.1 z.2 - v z.1 z.2‖)
      (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict (ball (0 : Plane) S))))
    (hTube : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc a b)).prod
      (volume.restrict (ball (0 : Plane) R))), Y z.1 z.2 ∈ ball (0 : Plane) S) :
    ∀ t ∈ Icc a b,
      Integrable (fun z ↦ Real.log (1 + ‖X t z - Y t z‖ / δ))
        (volume.restrict (ball (0 : Plane) R)) ∧
      (∫ z in ball (0 : Plane) R, Real.log (1 + ‖X t z - Y t z‖ / δ)) ≤
        64 * FlowPathCosts.ballFactor q R * PlaneMaximal.normConstant q *
          (∫ s in Icc a b, (eLpNorm (J s) (ENNReal.ofReal q) volume).toReal) +
        δ⁻¹ * ∫ s in Icc a b, ∫ x in ball (0 : Plane) S, ‖u s x - v s x‖ := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let ν : Measure Plane := volume.restrict (ball (0 : Plane) R)
  obtain ⟨G, hGm, hG0, _hGq, hGI, hGa, hGb⟩ :=
    FlowPathCosts.exists_joint_sobolev_path_costs hp hq hu hJm hweak hup hJq hJNI
      hXm hYm hX hY R
  have he := FlowPathCosts.integrable_local_error_path
    (E := fun t x ↦ ‖u t x - v t x‖) hYm hY R S hlocal hTube
  let g : ℝ × Plane → ℝ := fun z ↦ G z.1 (X z.1 z.2) + G z.1 (Y z.1 z.2)
  let e : ℝ × Plane → ℝ := fun z ↦ ‖u z.1 (Y z.1 z.2) - v z.1 (Y z.1 z.2)‖
  have hgi : Integrable g (μ.prod ν) := hGI
  have hei : Integrable e (μ.prod ν) := he.1
  have hgtime := hgi.integral_prod_right
  have hetime := hei.integral_prod_right
  have hpathsR := hpaths.filter_mono (ae_mono
    (Measure.restrict_le_self : ν ≤ volume))
  have hlog : ∀ᵐ z ∂ν, ∀ t ∈ Icc a b,
      Real.log (1 + ‖X t z - Y t z‖ / δ) ≤
        32 * (∫ s, g (s, z) ∂μ) + δ⁻¹ * (∫ s, e (s, z) ∂μ) := by
    filter_upwards [hpathsR, hGa, he.2.1] with z hz hg hez
    have hpw : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
        ‖u t (X t z) - u t (Y t z)‖ ≤
          32 * ‖X t z - Y t z‖ * (G t (X t z) + G t (Y t z)) :=
      hg.2.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
    have hgz : ∀ s, 0 ≤ g (s, z) := fun s ↦ add_nonneg (hG0 _ _) (hG0 _ _)
    have hepos : ∀ s, 0 ≤ e (s, z) := fun _ ↦ norm_nonneg _
    have hscalar := LogDistanceAC.separation_le_integral hab hδ (by norm_num : (0:ℝ) ≤ 32)
      hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
      (Eventually.of_forall hgz) hpw hg.1 hez
    intro t ht
    have hgm : (∫ s in a..t, g (s, z)) ≤ ∫ s, g (s, z) ∂μ := by
      rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
      exact integral_mono_measure
        (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl)
        (Eventually.of_forall hgz) hg.1
    have hem : (∫ s in a..t, e (s, z)) ≤ ∫ s, e (s, z) ∂μ := by
      rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
      exact integral_mono_measure
        (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl)
        (Eventually.of_forall hepos) hez
    exact (hscalar.2 t ht).trans (add_le_add
      (mul_le_mul_of_nonneg_left hgm (by norm_num))
      (mul_le_mul_of_nonneg_left hem (inv_nonneg.mpr hδ.le)))
  have hGB : (∫ z, ∫ s, g (s, z) ∂μ ∂ν) ≤
      2 * FlowPathCosts.ballFactor q R * PlaneMaximal.normConstant q *
        ∫ s, (eLpNorm (J s) (ENNReal.ofReal q) volume).toReal ∂μ := by
    have heq (t : ℝ) (z : Plane) :
        ‖G t (X t z) + G t (Y t z)‖ = G t (X t z) + G t (Y t z) :=
      Real.norm_of_nonneg (add_nonneg (hG0 _ _) (hG0 _ _))
    simpa only [g, μ, ν, heq] using hGb
  have hEB : (∫ z, ∫ s, e (s, z) ∂μ ∂ν) ≤
      ∫ s in Icc a b, ∫ x in ball (0 : Plane) S, ‖u s x - v s x‖ := by
    rw [← integral_prod_symm _ hei, integral_prod _ hei]
    simpa only [e, μ, Real.norm_eq_abs, abs_norm] using he.2.2
  intro t ht
  have hm : AEStronglyMeasurable (fun z ↦ Real.log (1 + ‖X t z - Y t z‖ / δ)) ν := by
    exact ((((hXm.of_uncurry_left.sub hYm.of_uncurry_left).norm.div_const δ).const_add 1).log).aestronglyMeasurable
  have hnonneg (z : Plane) : 0 ≤ Real.log (1 + ‖X t z - Y t z‖ / δ) := by
    exact Real.log_nonneg (by have := div_nonneg (norm_nonneg (X t z - Y t z)) hδ.le; linarith)
  have hdom : ∀ᵐ z ∂ν, ‖Real.log (1 + ‖X t z - Y t z‖ / δ)‖ ≤
      32 * (∫ s, g (s, z) ∂μ) + δ⁻¹ * (∫ s, e (s, z) ∂μ) := by
    filter_upwards [hlog] with z hz
    rw [Real.norm_of_nonneg (hnonneg z)]
    exact hz t ht
  have hboundI := (hgtime.const_mul 32).add (hetime.const_mul δ⁻¹)
  have hli := hboundI.mono' hm hdom
  refine ⟨hli, ?_⟩
  calc
    _ ≤ ∫ z, 32 * (∫ s, g (s, z) ∂μ) + δ⁻¹ * (∫ s, e (s, z) ∂μ) ∂ν :=
      integral_mono_ae hli hboundI (hlog.mono fun _ hz ↦ hz t ht)
    _ = 32 * (∫ z, ∫ s, g (s, z) ∂μ ∂ν) + δ⁻¹ * (∫ z, ∫ s, e (s, z) ∂μ ∂ν) := by
      rw [integral_add (hgtime.const_mul _) (hetime.const_mul _),
        integral_const_mul, integral_const_mul]
    _ ≤ 32 * (2 * FlowPathCosts.ballFactor q R * PlaneMaximal.normConstant q *
        ∫ s, (eLpNorm (J s) (ENNReal.ofReal q) volume).toReal ∂μ) +
        δ⁻¹ * (∫ s in Icc a b, ∫ x in ball (0 : Plane) S, ‖u s x - v s x‖) :=
      add_le_add (mul_le_mul_of_nonneg_left hGB (by norm_num))
        (mul_le_mul_of_nonneg_left hEB (inv_nonneg.mpr hδ.le))
    _ = _ := by dsimp only [μ]; ring

end EulerLean.Euler.LogarithmicFlowEstimate
