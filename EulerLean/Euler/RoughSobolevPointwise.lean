import EulerLean.Foundation.PlaneSobolevC1
import EulerLean.Euler.MollifiedWeakGradient
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Genuine rough Sobolev pointwise comparison using the actual weak Jacobian

Source PDF p.66, the pointwise estimate preceding the logarithmic inverse-flow
comparison. For actual u in Lp (any p>=1, including infinity) with genuine weak
Jacobian J in Lq, q>1, the bound holds outside ONE measurable null set before
BOTH arbitrary points, using the SAME actual all-radii maximal norm density
G=M(|J|). No classical differentiability or continuity of u is assumed.
No global L1 Jacobian, velocity Lq/L2, support or infinity-vorticity input is used.

The actual positive compact convolution's norm integrand is jointly integrable
on each observation ball BEFORE Fubini. Reflected translations and the genuine
all-ball maximal inequality prove every ball-gradient average bound for the
actual smooth mollification with majorant rho*G. The proved C1 estimate then
holds pointwise for EVERY pair, with constant8. Primary mathlib's genuine AE
bump approximation for locally integrable functions applies to BOTH u and G.
Their common conull set passes the pointwise inequality to the ORIGINAL u.
No approximate-identity limit, exceptional set or Sobolev inequality is assumed.

The canonical corollary constructs the actual measurable nonnegative G and
its genuine finite Lq norm from ONLY real vorticity L1/Lq, q>=3, via the proved
physical weak Jacobian and strong maximal bounds. The source velocity has its
original pointwise convolution representative and normalization throughout.
Joint-time selection/pullback, logarithmic flow bounds and Sobolev flow existence
remain separate. No private proof or WIP module is imported.
-/

noncomputable section
namespace EulerLean.Euler.RoughSobolevPointwise
open Set Filter MeasureTheory Metric CompactConvolutionLp
open scoped ENNReal Topology Convolution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- The scalar norm convolution is genuinely jointly integrable on any finite observation ball. -/
theorem integrable_norm_convolution_on_ball {q : ℝ} (hq : 1 ≤ q)
    {f : Plane → F} (hf : MemLp f (ENNReal.ofReal q) volume)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (hpos : ∀ y, 0 ≤ ρ y) (x : Plane) (R : ℝ) :
    Integrable (fun z : Plane × Plane ↦ ρ z.2 * ‖f (z.1 - z.2)‖)
      ((volume.restrict (ball x R)).prod volume) := by
  have hq' : 1 ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have hm := hρ.continuous.aestronglyMeasurable.convolution_integrand
    (μ := volume) (ν := volume) (ContinuousLinearMap.lsmul ℝ ℝ) hf.norm.aestronglyMeasurable
  have hm' : AEStronglyMeasurable (fun z : Plane × Plane ↦ ρ z.2 * ‖f (z.1 - z.2)‖)
      ((volume.restrict (ball x R)).prod volume) := by
    apply hm.mono_measure
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  apply (integrable_prod_iff hm').mpr
  constructor
  · exact Filter.Eventually.of_forall fun z ↦ integrable_integrand hq' hf.norm hρ hc z
  · have hi : IntegrableOn (convolve ρ (fun z ↦ ‖f z‖)) (ball x R) volume :=
      ((contDiff_convolve hq' hf.norm hρ hc).continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall x R)).mono_set ball_subset_closedBall
    apply hi.congr
    filter_upwards with z
    simp only [Real.norm_of_nonneg (mul_nonneg (hpos _) (norm_nonneg _)),
      convolve, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- A translated ball has the SAME genuine norm integral as its translated integrand. -/
theorem integral_ball_sub (f : Plane → F) (x y : Plane) (R : ℝ) :
    (∫ z in ball x R, ‖f (z - y)‖) = ∫ z in ball (x - y) R, ‖f z‖ := by
  have h := (measurePreserving_add_left volume y).setIntegral_preimage_emb
    (measurableEmbedding_addLeft y) (fun z ↦ ‖f (z - y)‖) (ball x R)
  rw [preimage_add_ball] at h
  simpa only [add_sub_cancel_left] using h.symm

/-- A nonnegative compact kernel preserves the ACTUAL maximal-gradient ball bounds.
Every tested integral and the product integral are proved integrable before Fubini. -/
theorem integral_ball_norm_convolve_le {q : ℝ} (hq : 1 < q)
    {f : Plane → F} (hf : MemLp f (ENNReal.ofReal q) volume)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (hpos : ∀ y, 0 ≤ ρ y) (x : Plane) {R : ℝ} (hR : 0 < R) :
    (∫ z in ball x R, ‖convolve ρ f z‖) ≤
      convolve ρ (PlaneMaximal.realCentered (fun z ↦ ‖f z‖ₑ)) x *
        (volume (ball x R)).toReal := by
  have hq' : 1 ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq.le
  have hj := integrable_norm_convolution_on_ball hq.le hf hρ hc hpos x R
  have hG := (PlaneMaximal.memLp_realCentered_enorm hq hf).1
  have hRG := integrable_integrand hq' hG hρ hc x
  have hleft : IntegrableOn (fun z ↦ ‖convolve ρ f z‖) (ball x R) volume :=
    (((contDiff_convolve hq' hf hρ hc).continuous.norm.continuousOn).integrableOn_compact
      (isCompact_closedBall x R)).mono_set ball_subset_closedBall
  have hraw : ∀ᵐ y, (∫ z in ball x R, ‖f (z - y)‖) ≤
      PlaneMaximal.realCentered (fun z ↦ ‖f z‖ₑ) (x - y) * (volume (ball x R)).toReal := by
    have hgood := ((volume : Measure Plane).measurePreserving_sub_left x).quasiMeasurePreserving.ae
      (PlaneMaximal.ae_ball_average_norm_le hq hf)
    filter_upwards [hgood] with y hy
    rw [integral_ball_sub]
    have hv : 0 < (volume (ball (x - y) R)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume _ hR).ne' measure_ball_ne_top
    have hb := (div_le_iff₀ hv).mp (hy R hR)
    simpa only [Complex.volume_ball] using hb
  calc
    _ ≤ ∫ z in ball x R, ∫ y, ρ y * ‖f (z - y)‖ := by
      apply integral_mono_ae hleft hj.integral_prod_left
      filter_upwards with z
      change ‖∫ y, ρ y • f (z - y)‖ ≤ _
      simpa only [norm_smul, Real.norm_of_nonneg (hpos _)] using
        norm_integral_le_integral_norm (fun y ↦ ρ y • f (z - y))
    _ = ∫ y, ρ y * ∫ z in ball x R, ‖f (z - y)‖ := by
      rw [integral_integral_swap hj]
      simp_rw [integral_const_mul]
    _ ≤ ∫ y, ρ y *
        (PlaneMaximal.realCentered (fun z ↦ ‖f z‖ₑ) (x - y) * (volume (ball x R)).toReal) := by
      have hLi := hj.integral_prod_right
      simp_rw [integral_const_mul] at hLi
      have hRi := hRG.mul_const (volume (ball x R)).toReal
      apply integral_mono_ae hLi
        (by simpa only [smul_eq_mul, mul_assoc] using hRi)
      filter_upwards [hraw] with y hy
      exact mul_le_mul_of_nonneg_left hy (hpos y)
    _ = _ := by
      simp only [← mul_assoc, integral_mul_const, convolve, convolution_def,
        ContinuousLinearMap.lsmul_apply, smul_eq_mul]

/-- Actual weak derivatives yield the pointwise Sobolev comparison outside ONE measurable
null set, before BOTH arbitrary points. The maximal density is constructed from the SAME J. -/
theorem exists_null_pointwise_weak_gradient {u : Plane → Plane}
    {J : Plane → Plane →L[ℝ] Plane} (hweak : CanonicalWeakGradient.IsWeakJacobian u J)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hu : MemLp u p volume)
    {q : ℝ} (hq : 1 < q) (hJ : MemLp J (ENNReal.ofReal q) volume) :
    ∃ s : Set Plane, MeasurableSet s ∧ volume s = 0 ∧
      ∀ x ∉ s, ∀ y ∉ s,
        ‖u x - u y‖ ≤ 8 * ‖x - y‖ *
          (PlaneMaximal.realCentered (fun z ↦ ‖J z‖ₑ) x +
            PlaneMaximal.realCentered (fun z ↦ ‖J z‖ₑ) y) := by
  let G : Plane → ℝ := PlaneMaximal.realCentered (fun z ↦ ‖J z‖ₑ)
  have hG : MemLp G (ENNReal.ofReal q) volume :=
    (PlaneMaximal.memLp_realCentered_enorm hq hJ).1
  have hq' : 1 ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq.le
  have hratio : ∀ᶠ n : ℕ in atTop,
      (MollifierApproximation.bump n).rOut ≤ 2 * (MollifierApproximation.bump n).rIn := by
    filter_upwards with n
    change MollifierApproximation.radius n ≤ 2 * (MollifierApproximation.radius n / 2)
    linarith
  have hlimu : ∀ᵐ x, Tendsto (fun n ↦ convolve (MollifierApproximation.mollifier n) u x)
      atTop (𝓝 (u x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := MollifierApproximation.bump) (μ := volume)
      MollifierApproximation.radius_tendsto_zero hratio (hu.locallyIntegrable hp)
  have hlimG : ∀ᵐ x, Tendsto (fun n ↦ convolve (MollifierApproximation.mollifier n) G x)
      atTop (𝓝 (G x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := MollifierApproximation.bump) (μ := volume)
      MollifierApproximation.radius_tendsto_zero hratio (hG.locallyIntegrable hq')
  have hbound (n : ℕ) (x y : Plane) :
      ‖convolve (MollifierApproximation.mollifier n) u x -
        convolve (MollifierApproximation.mollifier n) u y‖ ≤
          8 * ‖x - y‖ * (convolve (MollifierApproximation.mollifier n) G x +
            convolve (MollifierApproximation.mollifier n) G y) := by
    have hρ := MollifierApproximation.contDiff_mollifier n
    have hc := MollifierApproximation.hasCompactSupport_mollifier n
    have hpos := MollifierApproximation.mollifier_nonneg n
    have hC1 : ContDiff ℝ 1 (convolve (MollifierApproximation.mollifier n) u) :=
      (contDiff_convolve hp hu hρ hc).of_le (by simp)
    have hballs (a : Plane) (r : ℝ) (hr : 0 < r) :
        (∫ z in ball a r, ‖fderiv ℝ (convolve (MollifierApproximation.mollifier n) u) z‖) ≤
          convolve (MollifierApproximation.mollifier n) G a * (volume (ball a r)).toReal := by
      simp_rw [MollifiedWeakGradient.fderiv_convolve_eq hweak hp hu hq' hJ hρ hc]
      exact integral_ball_norm_convolve_le hq hJ hρ hc hpos a hr
    exact PlaneSobolevC1.norm_sub_le_eight_mul_ball_gradient_bounds hC1 x y
      (fun r hr _ ↦ hballs x r hr) (fun r hr _ ↦ hballs y r hr)
  obtain ⟨s, hsub, hsm, hs⟩ := exists_measurable_superset_of_null (ae_iff.mp (hlimu.and hlimG))
  refine ⟨s, hsm, hs, ?_⟩
  intro x hx y hy
  have hgoodx : Tendsto (fun n ↦ convolve (MollifierApproximation.mollifier n) u x)
      atTop (𝓝 (u x)) ∧ Tendsto (fun n ↦ convolve (MollifierApproximation.mollifier n) G x)
      atTop (𝓝 (G x)) := by
    by_contra hn
    exact hx (hsub hn)
  have hgoody : Tendsto (fun n ↦ convolve (MollifierApproximation.mollifier n) u y)
      atTop (𝓝 (u y)) ∧ Tendsto (fun n ↦ convolve (MollifierApproximation.mollifier n) G y)
      atTop (𝓝 (G y)) := by
    by_contra hn
    exact hy (hsub hn)
  exact le_of_tendsto_of_tendsto (hgoodx.1.sub hgoody.1).norm
    ((hgoodx.2.add hgoody.2).const_mul (8 * ‖x - y‖)) (Filter.Eventually.of_forall fun n ↦ hbound n x y)

/-- For the ORIGINAL canonical velocity, every weak-Jacobian and maximal-Lq premise is
DISCHARGED from actual vorticity L1/Lq. No velocity Lq/L2, infinity or support input. -/
theorem canonical_pointwise_and_norm {q : ℝ} (hq : 3 ≤ q) {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hqq : MemLp ω (ENNReal.ofReal q) volume) :
    ∃ G : Plane → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧ MemLp G (ENNReal.ofReal q) volume ∧
      (eLpNorm G (ENNReal.ofReal q) volume).toReal ≤ PlaneMaximal.normConstant q *
        (RieszLpBounds.largeQConstant * q * (eLpNorm ω (ENNReal.ofReal q) volume).toReal) ∧
      ∃ s : Set Plane, MeasurableSet s ∧ volume s = 0 ∧
        ∀ x ∉ s, ∀ y ∉ s,
          ‖canonicalVelocity ω x - canonicalVelocity ω y‖ ≤ 8 * ‖x - y‖ * (G x + G y) := by
  let h2 := SmoothL1LqApproximation.memLp_two (by linarith : 2 < q) h1 hqq
  let J : Plane → Plane →L[ℝ] Plane := RieszGradientL2.applyFunction h2
  let G : Plane → ℝ := PlaneMaximal.realCentered (fun z ↦ ‖J z‖ₑ)
  have hgrad := CanonicalWeakGradient.canonical_weak_jacobian_linear_bound hq h1 hqq
  have hG := PlaneMaximal.memLp_realCentered_enorm (by linarith : 1 < q) hgrad.2.1
  have hm : Measurable G :=
    (PlaneMaximal.measurable_maximal_of_aemeasurable
      (fun r : Ioi (0 : ℝ) ↦ r.val) (fun r ↦ r.property)
      hgrad.2.1.enorm.aestronglyMeasurable.aemeasurable).ennreal_toReal
  refine ⟨G, hm, fun _ ↦ ENNReal.toReal_nonneg, hG.1, ?_, ?_⟩
  · exact hG.2.trans (mul_le_mul_of_nonneg_left hgrad.2.2 (PlaneMaximal.normConstant_pos (by linarith)).le)
  · exact exists_null_pointwise_weak_gradient hgrad.1 le_top
      (memLp_top_canonicalVelocity (by linarith : 2 < q) h1 hqq)
      (by linarith : 1 < q) hgrad.2.1

end EulerLean.Euler.RoughSobolevPointwise
