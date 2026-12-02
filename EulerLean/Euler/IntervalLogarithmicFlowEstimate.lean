import EulerLean.Euler.LogarithmicFlowEstimate
import EulerLean.Euler.IntervalFlow
import EulerLean.Euler.FlowSupport
import Mathlib.Topology.Order.ProjIcc

/-!
# Logarithmic comparison for actual interval regular Lagrangian flows

The physical interval is [0,T], T>=0. Its actual RLF maps need only their
interval-subtype joint measurability. Continuous projection to [0,T] constructs
a genuinely measurable global extension which agrees with the original maps at
EVERY physical time. True absolute continuity transfers by interval agreement;
actual derivative jets transfer ONLY at interior times by neighborhood agreement.
No differentiability of a clipped trajectory at an endpoint is asserted.

Actual skew measure preservation pulls a genuine spacetime a.e. speed bound
along the second flow before Fubini. The true AC/ODE displacement estimate then
holds on ONE conull set of labels before ALL physical times. It supplies the
actual error tube B(R+U*T). Thus no trajectory tube, displacement, common-path
regularity or global-map measurability oracle remains in the final theorem.

The genuine weak Jacobian and time-L1 Lq norm, q>1, construct the Sobolev density
and supply both path costs. The final logarithmic estimate has constants depending
only on R and q, with NO terminal-time factor, and uses ONLY local spacetime drift
error L1 on the actual tube. It proves log integrability and the estimate at every
closed endpoint, including T=0. Existing actual RLFs remain inputs: neither rough
flow existence nor inverse maps nor uniform inverse convergence is claimed here.
-/

noncomputable section
namespace EulerLean.Euler.IntervalLogarithmicFlowEstimate
open Set Filter MeasureTheory Measure Metric
open scoped ENNReal Topology

def clampedMap {a b : ℝ} (hab : a ≤ b) (X : ℝ → Plane → Plane) (t : ℝ) (z : Plane) : Plane :=
  X (projIcc a b hab t) z

theorem clampedMap_eq {a b : ℝ} (hab : a ≤ b) (X : ℝ → Plane → Plane)
    {t : ℝ} (ht : t ∈ Icc a b) (z : Plane) : clampedMap hab X t z = X t z := by
  simp only [clampedMap, projIcc_of_mem hab ht]

theorem measurable_clampedMap {a b : ℝ} (hab : a ≤ b) {X : ℝ → Plane → Plane}
    (hm : Measurable (fun p : Icc a b × Plane ↦ X p.1 p.2)) :
    Measurable (Function.uncurry (clampedMap hab X)) := by
  exact hm.comp (((continuous_projIcc (h := hab)).measurable.comp measurable_fst).prodMk measurable_snd)

theorem absolutelyContinuous_clampedMap {a b : ℝ} (hab : a ≤ b)
    {X : ℝ → Plane → Plane} {z : Plane}
    (hx : AbsolutelyContinuousOnInterval (fun t ↦ X t z) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ clampedMap hab X t z) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hx ⊢
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := hx ε hε
  refine ⟨δ, hδ, fun E hE hlen ↦ ?_⟩
  have heq : (∑ i ∈ Finset.range E.1,
      dist (clampedMap hab X (E.2 i).1 z) (clampedMap hab X (E.2 i).2 z)) =
      ∑ i ∈ Finset.range E.1, dist (X (E.2 i).1 z) (X (E.2 i).2 z) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [clampedMap_eq hab X (by simpa only [uIcc_of_le hab] using (hE.1 i hi).1),
      clampedMap_eq hab X (by simpa only [uIcc_of_le hab] using (hE.1 i hi).2)]
  rw [heq]
  exact hb E hE hlen

theorem hasDerivAt_clampedMap {a b : ℝ} (hab : a ≤ b) {X : ℝ → Plane → Plane}
    {t : ℝ} {z d : Plane} (ht : t ∈ Ioo a b) (hx : HasDerivAt (fun s ↦ X s z) d t) :
    HasDerivAt (fun s ↦ clampedMap hab X s z) d t := by
  apply hx.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact clampedMap_eq hab X (Ioo_subset_Icc_self hs) z

/-- Actual spacetime speed pulls back through the genuine MP map before Fubini;
one common conull set of labels has displacement control at EVERY physical time. -/
theorem displacement_of_spacetime_bound {T U : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U)
    {v Y Yi : ℝ → Plane → Plane} (hf : Flow.IsInvertibleRegularLagrangianFlowOn T v Y Yi)
    (hspeed : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod volume), ‖v p.1 p.2‖ ≤ U) :
    ∀ᵐ z : Plane, ∀ t ∈ Icc 0 T, ‖Y t z - z‖ ≤ U * t := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  have hm := measurable_clampedMap hT hf.measurable
  have hMP : ∀ᵐ t ∂μ, MeasurePreserving (clampedMap hT Y t) volume volume := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have heq : clampedMap hT Y t = Y t := funext fun z ↦ clampedMap_eq hT Y ht z
    rw [heq]
    exact (hf.inverse_at t ht).measurePreserving
  have hskew : MeasurePreserving (fun p : ℝ × Plane ↦ (p.1, clampedMap hT Y p.1 p.2))
      (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product hm (hMP.mono fun _ ht ↦ ht.map_eq)
  have hbound := hskew.quasiMeasurePreserving.ae hspeed
  have hl := ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae hbound)
  filter_upwards [hf.trajectories, hl] with z hz hb
  intro t ht
  have hac := hz.1.mono (show uIcc 0 t ⊆ uIcc 0 T by
    simpa only [uIcc_of_le ht.1, uIcc_of_le hT] using Icc_subset_Icc le_rfl ht.2)
  have hode := hz.2.2.filter_mono
    (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2) le_rfl))
  have hs := hb.filter_mono
    (ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc le_rfl ht.2)) le_rfl))
  have hjet : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 t)),
      HasDerivAt (fun s ↦ Y s z) (v s (Y s z)) s ∧ ‖v s (Y s z)‖ ≤ U := by
    filter_upwards [hode, hs, ae_restrict_mem measurableSet_Ioo] with s ho hs hst
    change ‖v s (clampedMap hT Y s z)‖ ≤ U at hs
    rw [clampedMap_eq hT Y ⟨hst.1.le, hst.2.le.trans ht.2⟩ z] at hs
    exact ⟨ho, hs⟩
  simpa only [hz.2.1, sub_zero] using
    Flow.norm_sub_le_of_ac_ae_hasDerivAt ht.1 hU hac hjet

/-- The original interval-RLF hypotheses discharge global map regularity,
actual AC/ODE paths, common initial labels and the genuine trajectory tube. -/
theorem integral_log_le {T U δ R : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U) (hδ : 0 < δ)
    {u v X Xi Y Yi : ℝ → Plane → Plane} {J : ℝ → Plane → Plane →L[ℝ] Plane}
    (hXf : Flow.IsInvertibleRegularLagrangianFlowOn T u X Xi)
    (hYf : Flow.IsInvertibleRegularLagrangianFlowOn T v Y Yi)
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
    (hspeed : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod volume), ‖v p.1 p.2‖ ≤ U)
    (hlocal : Integrable (fun z : ℝ × Plane ↦ ‖u z.1 z.2 - v z.1 z.2‖)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume.restrict (ball (0 : Plane) (R+U*T))))) :
    ∀ t ∈ Icc 0 T,
      Integrable (fun z ↦ Real.log (1 + ‖X t z - Y t z‖ / δ))
        (volume.restrict (ball (0 : Plane) R)) ∧
      (∫ z in ball (0 : Plane) R, Real.log (1 + ‖X t z - Y t z‖ / δ)) ≤
        64 * FlowPathCosts.ballFactor q R * PlaneMaximal.normConstant q *
          (∫ s in Icc 0 T, (eLpNorm (J s) (ENNReal.ofReal q) volume).toReal) +
        δ⁻¹ * ∫ s in Icc 0 T, ∫ x in ball (0 : Plane) (R+U*T), ‖u s x - v s x‖ := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  have hXm := measurable_clampedMap hT hXf.measurable
  have hYm := measurable_clampedMap hT hYf.measurable
  have hX : ∀ᵐ t ∂μ, MeasurePreserving (clampedMap hT X t) volume volume := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have heq : clampedMap hT X t = X t := funext fun z ↦ clampedMap_eq hT X ht z
    rw [heq]
    exact (hXf.inverse_at t ht).measurePreserving
  have hY : ∀ᵐ t ∂μ, MeasurePreserving (clampedMap hT Y t) volume volume := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have heq : clampedMap hT Y t = Y t := funext fun z ↦ clampedMap_eq hT Y ht z
    rw [heq]
    exact (hYf.inverse_at t ht).measurePreserving
  have hpaths : ∀ᵐ z : Plane,
      AbsolutelyContinuousOnInterval (fun t ↦ clampedMap hT X t z) 0 T ∧
      AbsolutelyContinuousOnInterval (fun t ↦ clampedMap hT Y t z) 0 T ∧
      clampedMap hT X 0 z = clampedMap hT Y 0 z ∧
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (fun s ↦ clampedMap hT X s z) (u t (clampedMap hT X t z)) t ∧
        HasDerivAt (fun s ↦ clampedMap hT Y s z) (v t (clampedMap hT Y t z)) t := by
    filter_upwards [hXf.trajectories, hYf.trajectories] with z hx hy
    refine ⟨absolutelyContinuous_clampedMap hT hx.1,
      absolutelyContinuous_clampedMap hT hy.1, ?_, ?_⟩
    · rw [clampedMap_eq hT X ⟨le_rfl, hT⟩, clampedMap_eq hT Y ⟨le_rfl, hT⟩,
        hx.2.1, hy.2.1]
    · filter_upwards [hx.2.2, hy.2.2, ae_restrict_mem measurableSet_Ioo] with t hxt hyt ht
      rw [clampedMap_eq hT X (Ioo_subset_Icc_self ht),
        clampedMap_eq hT Y (Ioo_subset_Icc_self ht)]
      exact ⟨hasDerivAt_clampedMap hT ht hxt, hasDerivAt_clampedMap hT ht hyt⟩
  have hd := displacement_of_spacetime_bound hT hU hYf hspeed
  have hdisp : ∀ᵐ z ∂μ.prod volume, ‖clampedMap hT Y z.1 z.2 - z.2‖ ≤ U*T := by
    filter_upwards [(quasiMeasurePreserving_snd (μ := μ) (ν := (volume : Measure Plane))).ae hd,
      (quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure Plane))).ae
        (ae_restrict_mem measurableSet_Icc)] with z hz hzt
    rw [clampedMap_eq hT Y hzt]
    exact (hz z.1 hzt).trans (mul_le_mul_of_nonneg_left hzt.2 hU)
  have hTube := FlowPathCosts.ae_tube_of_displacement (le_refl (R+U*T)) hdisp
  have hb := LogarithmicFlowEstimate.integral_log_le hT hδ hp hq hu hJm hweak hup hJq hJNI
    hXm hYm hX hY hpaths hlocal hTube
  intro t ht
  simpa only [clampedMap_eq hT X ht, clampedMap_eq hT Y ht] using hb t ht

end EulerLean.Euler.IntervalLogarithmicFlowEstimate
