import EulerLean.Euler.IntervalLogarithmicFlowEstimate
import EulerLean.Foundation.TimeReflectionCosts

/-!
# Terminal-uniform logarithmic estimate for actual backward RLF families

Source PDF pp.65-66 uses the actual elapsed-backward-time drift -u(tau-s).
Every supplied backward family here is a genuine invertible interval RLF;
its existence is explicitly a remaining input, rather than inferred from a
logarithmic estimate. The weak spatial Jacobian of the actual reversed drift
is DERIVED as -J(tau-s) by genuine compact-test integrability and linearity.

Actual prefix reflection preserves measure, so joint measurability, finite Lq
membership, the speed bound and the true time-L1 Jacobian norm transfer from
ORIGINAL whole-slab data. The local drift error is integrable only on the fixed
common ball B(R+U*T). True restricted-measure domination and genuine Fubini
bound every reflected prefix by the SAME original whole-slab costs.

The actual interval-RLF estimate derives AC path calculus, common null sets,
trajectory tubes and endpoint log L1. The final bound holds for EVERY terminal
tau with constants independent of tau. No uncountable intersection of conull
label sets is used or needed. Neither rough forward/backward-flow existence,
identification with any preselected inverse maps nor convergence in measure
is claimed by this conditional-on-actual-RLF-family analytic component.
-/

noncomputable section
namespace EulerLean.Euler.UniformBackwardLogEstimate
open Set Filter MeasureTheory Measure Metric
open scoped ENNReal Topology

theorem weakJacobian_neg {u : Plane → Plane} {J : Plane → Plane →L[ℝ] Plane}
    (hw : CanonicalWeakGradient.IsWeakJacobian u J) :
    CanonicalWeakGradient.IsWeakJacobian (fun x ↦ -u x) (fun x ↦ -J x) := by
  intro ψ hψ hcψ e
  obtain ⟨h₁,h₂,heq⟩ := hw ψ hψ hcψ e
  refine ⟨?_,?_,?_⟩
  · exact h₁.neg.congr (Eventually.of_forall fun x ↦ by
      simp only [_root_.neg_apply, Pi.neg_apply, smul_neg])
  · exact h₂.neg.congr (Eventually.of_forall fun x ↦ by
      simp only [Pi.neg_apply, smul_neg])
  · simp only [_root_.neg_apply, smul_neg, integral_neg, heq, neg_neg]

/-- A genuine backward RLF family gives a terminal-uniform logarithmic estimate
from the ORIGINAL whole-slab costs; no backward-flow existence is assumed as a conclusion. -/
theorem integral_log_le {T U δ R : ℝ} (hU : 0 ≤ U) (hδ : 0 < δ)
    {u v : ℝ → Plane → Plane} {J : ℝ → Plane → Plane →L[ℝ] Plane}
    {X Xi Y Yi : ℝ → ℝ → Plane → Plane}
    (hflows : ∀ τ ∈ Icc 0 T,
      Flow.IsInvertibleRegularLagrangianFlowOn τ (fun s x ↦ -u (τ-s) x) (X τ) (Xi τ) ∧
      Flow.IsInvertibleRegularLagrangianFlowOn τ (fun s x ↦ -v (τ-s) x) (Y τ) (Yi τ))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {q : ℝ} (hq : 1 < q)
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod volume))
    (hJm : AEStronglyMeasurable (Function.uncurry J)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod volume))
    (hweak : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),
      CanonicalWeakGradient.IsWeakJacobian (u t) (J t))
    (hup : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), MemLp (u t) p volume)
    (hJq : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), MemLp (J t) (ENNReal.ofReal q) volume)
    (hJNI : Integrable (fun t ↦ (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal)
      ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hspeed : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod volume), ‖v z.1 z.2‖ ≤ U)
    (hlocal : Integrable (fun z : ℝ × Plane ↦ ‖u z.1 z.2 - v z.1 z.2‖)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume.restrict (ball (0 : Plane) (R+U*T))))) :
    ∀ τ ∈ Icc 0 T,
      Integrable (fun z ↦ Real.log (1 + ‖X τ τ z - Y τ τ z‖ / δ))
        (volume.restrict (ball (0 : Plane) R)) ∧
      (∫ z in ball (0 : Plane) R, Real.log (1 + ‖X τ τ z - Y τ τ z‖ / δ)) ≤
        64 * FlowPathCosts.ballFactor q R * PlaneMaximal.normConstant q *
          (∫ s in Icc 0 T, (eLpNorm (J s) (ENNReal.ofReal q) volume).toReal) +
        δ⁻¹ * ∫ s in Icc 0 T, ∫ x in ball (0 : Plane) (R+U*T), ‖u s x - v s x‖ := by
  intro τ hτ
  let ur : ℝ → Plane → Plane := fun s x ↦ -u (τ-s) x
  let vr : ℝ → Plane → Plane := fun s x ↦ -v (τ-s) x
  let Jr : ℝ → Plane → Plane →L[ℝ] Plane := fun s x ↦ -J (τ-s) x
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  let μτ : Measure ℝ := volume.restrict (Icc 0 τ)
  have hμ : μτ ≤ μ := Measure.restrict_mono (Icc_subset_Icc le_rfl hτ.2) le_rfl
  have hprod : μτ.prod (volume : Measure Plane) ≤ μ.prod volume :=
    Measure.prod_mono hμ le_rfl
  have hm := TimeReflectionCosts.measurePreserving_spacetime (volume : Measure Plane) τ
  have ht := TimeReflectionCosts.measurePreserving_time τ
  have hum : AEStronglyMeasurable (Function.uncurry ur) (μτ.prod volume) :=
    ((hu.mono_measure hprod).comp_measurePreserving hm).neg
  have hJrm : AEStronglyMeasurable (Function.uncurry Jr) (μτ.prod volume) :=
    ((hJm.mono_measure hprod).comp_measurePreserving hm).neg
  have hw : ∀ᵐ s ∂μτ, CanonicalWeakGradient.IsWeakJacobian (ur s) (Jr s) := by
    filter_upwards [ht.quasiMeasurePreserving.ae (hweak.filter_mono (ae_mono hμ))] with s hs
    exact weakJacobian_neg hs
  have hur : ∀ᵐ s ∂μτ, MemLp (ur s) p volume := by
    filter_upwards [ht.quasiMeasurePreserving.ae (hup.filter_mono (ae_mono hμ))] with s hs
    exact hs.neg
  have hJrq : ∀ᵐ s ∂μτ, MemLp (Jr s) (ENNReal.ofReal q) volume := by
    filter_upwards [ht.quasiMeasurePreserving.ae (hJq.filter_mono (ae_mono hμ))] with s hs
    exact hs.neg
  have hn := TimeReflectionCosts.integrable_prefix_and_bound hτ.2 hJNI
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
  have hnorm (s : ℝ) : eLpNorm (Jr s) (ENNReal.ofReal q) volume =
      eLpNorm (J (τ-s)) (ENNReal.ofReal q) volume := by
    change eLpNorm (-(J (τ-s))) (ENNReal.ofReal q) volume = _
    exact eLpNorm_neg (J (τ-s)) _ volume
  have hJN : Integrable (fun s ↦ (eLpNorm (Jr s) (ENNReal.ofReal q) volume).toReal) μτ := by
    simpa only [hnorm, μτ] using hn.1
  have hJB : (∫ s, (eLpNorm (Jr s) (ENNReal.ofReal q) volume).toReal ∂μτ) ≤
      ∫ s, (eLpNorm (J s) (ENNReal.ofReal q) volume).toReal ∂μ := by
    simpa only [hnorm, μτ, μ] using hn.2
  have hvb : ∀ᵐ z ∂μτ.prod volume, ‖vr z.1 z.2‖ ≤ U := by
    filter_upwards [hm.quasiMeasurePreserving.ae (hspeed.filter_mono (ae_mono hprod))] with z hz
    simpa only [vr, norm_neg] using hz
  have hball : ball (0 : Plane) (R+U*τ) ⊆ ball (0 : Plane) (R+U*T) :=
    ball_subset_ball (by nlinarith only [mul_le_mul_of_nonneg_left hτ.2 hU])
  have hsmall : μ.prod (volume.restrict (ball (0 : Plane) (R+U*τ))) ≤
      μ.prod (volume.restrict (ball (0 : Plane) (R+U*T))) :=
    Measure.prod_mono (show μ ≤ μ from le_rfl) (Measure.restrict_mono hball le_rfl)
  have hei := hlocal.mono_measure hsmall
  have he := TimeReflectionCosts.integrable_spacetime_prefix_and_bound hτ.2
    (volume.restrict (ball (0 : Plane) (R+U*τ))) hei
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have herr (s : ℝ) (x : Plane) : ‖ur s x - vr s x‖ = ‖u (τ-s) x - v (τ-s) x‖ := by
    change ‖-u (τ-s) x - -v (τ-s) x‖ = _
    calc
      _ = ‖-(u (τ-s) x - v (τ-s) x)‖ := congrArg norm (by abel)
      _ = _ := norm_neg _
  have her : Integrable (fun z : ℝ × Plane ↦ ‖ur z.1 z.2 - vr z.1 z.2‖)
      (μτ.prod (volume.restrict (ball (0 : Plane) (R+U*τ)))) := by
    simpa only [herr] using he.1
  have hefull : (∫ s in Icc 0 T, ∫ x in ball (0 : Plane) (R+U*τ), ‖u s x - v s x‖) ≤
      ∫ s in Icc 0 T, ∫ x in ball (0 : Plane) (R+U*T), ‖u s x - v s x‖ := by
    rw [← integral_prod _ hei, ← integral_prod _ hlocal]
    exact integral_mono_measure hsmall (Eventually.of_forall fun _ ↦ norm_nonneg _) hlocal
  have hEB : (∫ s in Icc 0 τ, ∫ x in ball (0 : Plane) (R+U*τ), ‖ur s x - vr s x‖) ≤
      ∫ s in Icc 0 T, ∫ x in ball (0 : Plane) (R+U*T), ‖u s x - v s x‖ := by
    simp_rw [herr]
    exact he.2.trans hefull
  have hf := hflows τ hτ
  have hb := IntervalLogarithmicFlowEstimate.integral_log_le hτ.1 hU hδ hf.1 hf.2
    hp hq hum hJrm hw hur hJrq hJN hvb her τ ⟨hτ.1, le_rfl⟩
  refine ⟨hb.1, hb.2.trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left hJB
    (mul_nonneg (by dsimp only [FlowPathCosts.ballFactor]; positivity)
      (PlaneMaximal.normConstant_pos hq).le))
    (mul_le_mul_of_nonneg_left hEB (inv_nonneg.mpr hδ.le))

end EulerLean.Euler.UniformBackwardLogEstimate
