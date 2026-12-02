import EulerLean.Patch.MatchingAdaptedPointTimeBoundsC1
import EulerLean.Patch.AdaptedTotalTimeBounds

/-!
# Actual finite-point plus matching-exterior temporal correction

The ORIGINAL totalCorrection is decomposed near the queried time only
AFTER genuine center continuity preserves all actual other-pole gaps
and puts the receiving center in the original matching-stream cylinder.
Spatial differentiability of P suffices for the exact finite-sum value
identity; no P time jet is introduced. The proved original finite-cluster
interaction derivative then adds to the true matching-P correction HD.

The rate retains the old clusterRate plus ONLY the fixed-base RADIAL
correctionRate. Point-direction material B, the actual E*H direction
change, full angular sign, Omega-prime term and circulation divisor are
unchanged. Rigid translation/rotation cancellation is inherited from the
proved actual interaction rate. This is the local sourcep78 ingredient;
actual centroid defects and final source-cost absorption are separate.
-/

noncomputable section
namespace EulerLean.Patch.MatchingAdaptedTotalTimeBoundsC1
open Set Filter Euler AdaptedRadius AdaptedTimeDerivative MaterialStreamHessian
open AdaptedInteractionTimeBounds AdaptedTotalTimeBounds
open scoped Topology

theorem actual_total_time_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : SpaceTime → ℝ} {V : SpaceTime → Plane} {I : Set ℝ} (hI : IsOpen I)
    {ε : ι → ℝ} {b : ι → ℝ → Plane} {θ Ω : ℝ → ℝ}
    {t Ω' ell r W₀ D₀ A B H E : ℝ} {c c' v : Plane} {W δ : ι → Plane} {y : Plane} (i : ι)
    (hell : 0 < ell) (hr : 0 < r) (hrl : r ≤ ell / 2)
    (hW₀ : 0 ≤ W₀) (hD₀ : 0 ≤ D₀) (hH0 : 0 ≤ H)
    (hθ : HasDerivAt θ (Ω t) t) (hΩ : HasDerivAt Ω Ω' t)
    (hb : ∀ j, HasDerivAt (b j) (c' + Ω t • perp (b j t - c) + W j + δ j) t)
    (hε : ∀ j, |ε j| = 1) (hsep : ∀ j, j ≠ i → ell ≤ ‖b i t - b j t‖)
    (hW : ∀ j, ‖W j‖ ≤ W₀) (hδ : ∀ j, ‖δ j‖ ≤ D₀)
    (hV : ContDiffOn ℝ 1 V (I ×ˢ Metric.ball (b i t) (2*r)))
    (hG : ContDiffOn ℝ 1 (spatialJacobian V) (I ×ˢ Metric.ball (b i t) (2*r)))
    (hSlice : ∀ s ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V (s,x)) (Metric.ball (b i t) (2*r)))
    (hdiv : ∀ s ∈ I, ∀ x ∈ Metric.ball (b i t) (2*r),
      LinearMap.trace ℝ Plane (spatialJacobian V (s,x)).toLinearMap = 0)
    (hP : ∀ s ∈ I, DifferentiableOn ℝ (fun x => P (s,x)) (Metric.ball (b i t) (2*r)))
    (hmatch : ∀ p ∈ I ×ˢ Metric.ball (b i t) (2*r), StreamTestDerivatives.streamTest P p = V p)
    (ht : t ∈ I)
    (hE : ‖c' + Ω t • perp (b i t-c) + W i + δ i-v‖ ≤ E)
    (hA : ∀ x : Plane, ‖x-b i t‖ < 2*r → ‖spatialJacobian V (t,x)‖ ≤ A)
    (hB : ∀ x : Plane, ‖x-b i t‖ < 2*r → ‖materialJacobian V v (t,x)‖ ≤ B)
    (hH : ∀ x : Plane, ‖x-b i t‖ < 2*r → ‖spatialHessian V (t,x)‖ ≤ H)
    (hy : ‖y‖ < r) :
    HasDerivAt (fun s => totalCorrection ε b θ Ω P i s y)
      (clusterRate ε b θ i t W δ y +
        correctionRate (ParametricStreamFunction.stream V (b i t)) (b i t) (θ t) (ε i) Ω' (Ω t) t
          (c' + Ω t • perp (b i t-c) + W i + δ i) y) t ∧
      |clusterRate ε b θ i t W δ y +
        correctionRate (ParametricStreamFunction.stream V (b i t)) (b i t) (θ t) (ε i) Ω' (Ω t) t
          (c' + Ω t • perp (b i t-c) + W i + δ i) y| ≤
        ((4 * Fintype.card ι / ell^3) * (W₀+D₀) + B + E*H + |Ω t| * A + |Ω'| / 2) * ‖y‖^2 := by
  have hp := actual_cluster_time_bound hell hW₀ hD₀ i hθ hb hε hsep hW hδ (hy.le.trans hrl)
  have he := MatchingAdaptedPointTimeBoundsC1.actual_time_bound hI hr hV hG hSlice hdiv hP hmatch
    ht (hb i) hθ hΩ (hε i) hH0 hE hA hB hH hy
  have hsepEvent : ∀ᶠ s in 𝓝 t, ∀ j, j ≠ i → b i s ≠ b j s := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ hji => (hji hj).elim
    · have hne : b i t-b j t ≠ 0 := norm_pos_iff.mp (hell.trans_le (hsep j hj))
      have hc := (hb i).continuousAt.sub (hb j).continuousAt
      filter_upwards [hc.eventually (eventually_ne_nhds hne)] with s hs
      exact fun _ => sub_ne_zero.mp hs
  have h2r : 0 < 2*r := by positivity
  have hNear : ∀ᶠ s in 𝓝 t, (s,b i s) ∈ I ×ˢ Metric.ball (b i t) (2*r) :=
    (continuousAt_id.prodMk (hb i).continuousAt).preimage_mem_nhds
      ((hI.prod Metric.isOpen_ball).mem_nhds ⟨ht,Metric.mem_ball_self h2r⟩)
  have heq : (fun s => totalCorrection ε b θ Ω P i s y) =ᶠ[𝓝 t]
      (fun s => interactionCorrection ε b θ i s y + timeCorrection P (b i) θ Ω (ε i) s y) := by
    filter_upwards [hsepEvent,hNear] with s hss hdom
    exact correction_regularPointStream_eq ε (fun j => b j s) i hss
      ((hP s hdom.1).differentiableAt (Metric.isOpen_ball.mem_nhds hdom.2)) (θ s) (Ω s) y
  refine ⟨(hp.1.add he.1).congr_of_eventuallyEq heq,?_⟩
  exact (abs_add_le _ _).trans ((add_le_add hp.2 he.2).trans_eq (by ring))

end EulerLean.Patch.MatchingAdaptedTotalTimeBoundsC1
