import EulerLean.Patch.MaterialStreamHessian
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Genuine local smooth extension for radial stream identities

Two actual smooth bump functions extend a field smooth on an open product
to a globally smooth field. The extension equals the original on a smaller
open product containing the entire radial segment. No divergence assertion
is made for the extension outside that smaller product. The actual radial
streams therefore coincide locally, without altering the source field.
-/

noncomputable section

namespace EulerLean.Patch.LocalStreamExtension

open Set Filter MeasureTheory Euler Euler.LocalStreamFunction AdaptedTimeDerivative
open scoped Topology

theorem exists_smooth_extension {V : SpaceTime → Plane} {I : Set ℝ} (hI : IsOpen I)
    {b : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (I ×ˢ Metric.ball b r))
    {t : ℝ} (ht : t ∈ I) {x : Plane} (hx : x ∈ Metric.ball b r) :
    ∃ (J : Set ℝ) (s : ℝ) (W : SpaceTime → Plane),
      IsOpen J ∧ t ∈ J ∧ J ⊆ I ∧ 0 < s ∧ s < r ∧ x ∈ Metric.ball b s ∧
      ContDiff ℝ (⊤ : ℕ∞) W ∧ EqOn W V (J ×ˢ Metric.ball b s) := by
  obtain ⟨δ, hδ, hδI⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds ht)
  have hxr : dist x b < r := hx
  let s := (dist x b + r) / 2
  let sOut := (s + r) / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hxs : dist x b < s := by dsimp [s]; linarith
  have hsr : s < r := by dsimp [s]; linarith
  have hsOut : s < sOut := by dsimp [sOut]; linarith
  have hsOutr : sOut < r := by dsimp [sOut]; linarith
  let bt : ContDiffBump t :=
    { rIn := δ / 4
      rOut := δ / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let bx : ContDiffBump b :=
    { rIn := s
      rOut := sOut
      rIn_pos := hs
      rIn_lt_rOut := hsOut }
  let χ : SpaceTime → ℝ := fun p => bt p.1 * bx p.2
  let W : SpaceTime → Plane := fun p => χ p • V p
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ :=
    (bt.contDiff.comp contDiff_fst).mul (bx.contDiff.comp contDiff_snd)
  have hsupp : Function.support χ ⊆ Metric.closedBall t (δ / 2) ×ˢ Metric.closedBall b sOut := by
    intro p hp
    change bt p.1 * bx p.2 ≠ 0 at hp
    have htmem : p.1 ∈ Metric.ball t bt.rOut := by
      rw [← bt.support_eq]
      exact (mul_ne_zero_iff.mp hp).1
    have hxmem : p.2 ∈ Metric.ball b bx.rOut := by
      rw [← bx.support_eq]
      exact (mul_ne_zero_iff.mp hp).2
    exact ⟨Metric.ball_subset_closedBall htmem, Metric.ball_subset_closedBall hxmem⟩
  have htsupp : tsupport χ ⊆ I ×ˢ Metric.ball b r := by
    have hc : tsupport χ ⊆ Metric.closedBall t (δ / 2) ×ˢ Metric.closedBall b sOut :=
      closure_minimal hsupp (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)
    intro p hp
    have hm := hc hp
    refine ⟨hδI (show p.1 ∈ Metric.ball t δ from lt_of_le_of_lt hm.1 (by linarith : δ / 2 < δ)), ?_⟩
    exact lt_of_le_of_lt hm.2 hsOutr
  have hW : ContDiff ℝ (⊤ : ℕ∞) W := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ I ×ˢ Metric.ball b r
    · exact hχ.contDiffAt.smul (hV.contDiffAt ((hI.prod Metric.isOpen_ball).mem_nhds hp))
    · have hχzero : χ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (htsupp h))
      have hzero : W =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [hχzero] with q hq
        simp only [W, hq, Pi.zero_apply, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  refine ⟨Metric.ball t (δ / 4), s, W, Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity), ?_, hs, hsr, hxs, hW, ?_⟩
  · intro u hu
    exact hδI (lt_trans hu (by linarith : δ / 4 < δ))
  · intro p hp
    have htone := bt.one_of_mem_closedBall (Metric.ball_subset_closedBall hp.1)
    have hxone := bx.one_of_mem_closedBall (Metric.ball_subset_closedBall hp.2)
    simp only [W, χ, htone, hxone, one_mul, one_smul]

/-- Agreement on the provided product implies agreement of the literal
radial integrals there; all intervening radial points stay in the ball. -/
theorem stream_eq_of_eqOn {V W : SpaceTime → Plane} {I : Set ℝ} {b : Plane} {r : ℝ}
    (hr : 0 < r) (heq : EqOn V W (I ×ˢ Metric.ball b r))
    {t : ℝ} (ht : t ∈ I) {x : Plane} (hx : x ∈ Metric.ball b r) :
    ParametricStreamFunction.stream V b (t, x) = ParametricStreamFunction.stream W b (t, x) := by
  unfold ParametricStreamFunction.stream LocalStreamFunction.stream
  apply intervalIntegral.integral_congr
  intro a ha
  have hamem : a ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ha
  have hseg := LocalStreamFunction.radial_segment_mem hr hx hamem
  change formMap (V (t, b + a • (x - b))) (x - b) =
    formMap (W (t, b + a • (x - b))) (x - b)
  rw [heq ⟨ht, hseg⟩]

/-- Actual joint smoothness at a queried point follows from local joint
smoothness on the given product. No global regularity of V is required. -/
theorem contDiffAt_stream {V : SpaceTime → Plane} {I : Set ℝ} (hI : IsOpen I)
    {b : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (I ×ˢ Metric.ball b r))
    {t : ℝ} (ht : t ∈ I) {x : Plane} (hx : x ∈ Metric.ball b r) :
    ContDiffAt ℝ (⊤ : ℕ∞) (ParametricStreamFunction.stream V b) (t, x) := by
  obtain ⟨J, s, W, hJ, htJ, _, hs, _, hxJ, hW, heq⟩ := exists_smooth_extension hI hr hV ht hx
  have hstream : ParametricStreamFunction.stream V b =ᶠ[𝓝 (t, x)]
      ParametricStreamFunction.stream W b := by
    filter_upwards [(hJ.prod Metric.isOpen_ball).mem_nhds (show (t, x) ∈ J ×ˢ Metric.ball b s from ⟨htJ, hxJ⟩)] with p hp
    exact stream_eq_of_eqOn hs (fun p hp => (heq hp).symm) hp.1 hp.2
  exact (ParametricStreamFunction.contDiff_stream hW b).contDiffAt.congr_of_eventuallyEq hstream

theorem contDiffOn_stream {V : SpaceTime → Plane} {I : Set ℝ} (hI : IsOpen I)
    {b : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (I ×ˢ Metric.ball b r)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ParametricStreamFunction.stream V b) (I ×ˢ Metric.ball b r) :=
  fun _ hp => (contDiffAt_stream hI hr hV hp.1 hp.2).contDiffWithinAt

end EulerLean.Patch.LocalStreamExtension
