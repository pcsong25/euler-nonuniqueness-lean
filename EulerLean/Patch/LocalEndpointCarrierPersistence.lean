import EulerLean.Patch.TwoTimeTransportedCarrier
import EulerLean.Patch.CanonicalCentroidC1

/-!
# Genuine local endpoint source-ball persistence on the original history

One actual endpoint carrier and a strict observer/source margin give a
two-sided closed collar strictly inside the SAME original larger interval.
The source center remains FROZEN at its endpoint value. Two-time actual
transport inflates its radius by ell/8; genuine observer C0 costs another
ell/8. No stopped geometry outside the physical unit slab is assumed.

The canonical-centroid consumer derives finite actual speed and original
centroid AC/C1 internally. This file proves geometry/carriers only, not
endpoint material derivatives, an outside Euler law or temporal infinity.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.LocalEndpointCarrierPersistence
open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

theorem exists_ball_collar {T U r s ell tstar : ℝ} (hU : 0 ≤ U) (hell : 0 < ell)
    (hstar : tstar ∈ Ioo (0 : ℝ) T)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (hspeed : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod volume), ‖u p.1 p.2‖ ≤ U)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htr : Flow.ExactTransportOn T μ μ₀ X)
    {a : ℝ → Plane} (ha : ContinuousOn a (Icc (0 : ℝ) T)) {b : Plane}
    (hcarrier : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b s → μ tstar x = 0)
    (hsep : r+s+ell ≤ ‖a tstar-b‖) :
    ∃ e > 0, Icc (tstar-e) (tstar+e) ⊆ Ioo (0 : ℝ) T ∧
      ∀ t ∈ Icc (tstar-e) (tstar+e),
        (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b (s+ell/8) → μ t x = 0) ∧
        r+(s+ell/8)+ell/2 ≤ ‖a t-b‖ := by
  have hT : 0 ≤ T := (hstar.1.trans hstar.2).le
  have haAt := ha.continuousAt (Icc_mem_nhds hstar.1 hstar.2)
  obtain ⟨d,hd,hclose⟩ := Metric.continuousAt_iff.mp haAt (ell/8) (by positivity)
  let e := min (tstar/2) (min ((T-tstar)/2) (min (d/2) ((ell/8)/(U+1))))
  have hUp : 0 < U+1 := by linarith only [hU]
  have he : 0 < e := lt_min (half_pos hstar.1)
    (lt_min (by linarith only [hstar.2]) (lt_min (by positivity) (div_pos (by positivity) hUp)))
  have he0 : e ≤ tstar/2 := min_le_left _ _
  have heT : e ≤ (T-tstar)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hed : e ≤ d/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have heU : e ≤ (ell/8)/(U+1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hInterval : Icc (tstar-e) (tstar+e) ⊆ Ioo (0 : ℝ) T := by
    intro t ht
    constructor <;> linarith only [ht.1,ht.2,he0,heT,hstar.1,hstar.2]
  refine ⟨e,he,hInterval,fun t ht => ?_⟩
  have htBig : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self (hInterval ht)
  have hdt : |t-tstar| ≤ e := abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hMotion : U*|t-tstar| ≤ ell/8 := by
    have hmult : e*(U+1) ≤ ell/8 := (le_div_iff₀ hUp).mp heU
    have hle := mul_le_mul_of_nonneg_left hdt hU
    nlinarith only [hmult,hle,he]
  have hCarrier := TwoTimeTransportedCarrier.carrier_at hT hU hflow hspeed htr
    (Ioo_subset_Icc_self hstar) htBig hcarrier
  have hSub : Metric.cthickening (U*|t-tstar|) (Metric.closedBall b s) ⊆ Metric.closedBall b (s+ell/8) := by
    intro x hx
    have hx' := Metric.cthickening_mono hMotion (Metric.closedBall b s) hx
    rw [(isCompact_closedBall b s).cthickening_eq_biUnion_closedBall (by positivity : 0 ≤ ell/8)] at hx'
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx'
    change dist y b ≤ s at hy
    change dist x y ≤ ell/8 at hxy
    have hdist := dist_triangle x y b
    exact hdist.trans (by change _ ≤ s+ell/8; linarith only [hy,hxy])
  refine ⟨?_,?_⟩
  · filter_upwards [hCarrier] with x hx hout
    exact hx (fun hin => hout (hSub hin))
  · have hsmall : dist t tstar < d := by
      rw [Real.dist_eq]
      exact hdt.trans_lt (hed.trans_lt (by linarith only [hd]))
    have haMove : ‖a t-a tstar‖ < ell/8 := by simpa only [dist_eq_norm] using hclose hsmall
    have htri := dist_triangle (a tstar) (a t) b
    simp only [dist_eq_norm,norm_sub_rev (a tstar) (a t)] at htri
    linarith only [htri,haMove,hsep,hell]

/-- The actual canonical total transport supplies finite speed; the
original observed tag supplies its true centroid AC/C1. No such regularity
or speed certificate is an input to this actual source-ball consumer. -/
theorem canonical_centroid_collar {T r s ell tstar : ℝ} (hell : 0 < ell)
    (hstar : tstar ∈ Ioo (0 : ℝ) T)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ₁ : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htr : Flow.ExactTransportOn T μ μ₀ X)
    {ν : ℝ → Plane → ℝ} {ν₀ : Plane → ℝ} (hνtr : Flow.ExactTransportOn T ν ν₀ X)
    (hν₁ : Integrable ν₀ volume) (hcν : HasCompactSupport ν₀)
    (hν : AEStronglyMeasurable (Function.uncurry ν)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) {b : Plane}
    (hcarrier : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b s → μ tstar x = 0)
    (hsep : r+s+ell ≤ ‖TransportMoment.centroid ν tstar-b‖) :
    AbsolutelyContinuousOnInterval (TransportMoment.centroid ν) 0 T ∧
      ContDiffOn ℝ 1 (TransportMoment.centroid ν) (Ioo 0 T) ∧
      ∃ e > 0, Icc (tstar-e) (tstar+e) ⊆ Ioo (0 : ℝ) T ∧
        ∀ t ∈ Icc (tstar-e) (tstar+e),
          (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b (s+ell/8) → μ t x = 0) ∧
          r+(s+ell/8)+ell/2 ≤ ‖TransportMoment.centroid ν t-b‖ := by
  have hT : 0 < T := hstar.1.trans hstar.2
  have hObs := CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ₁ hΩTop hνtr hν₁ hcν hν
  have hu := TransportedClusterCanonicalRegularity.source_field_inputs (ι := Unit) hT.le
    (fun _ => (1 : ℝ)) (μ := fun _ => Ω) (μ₀ := fun _ => Ω₀) hflow
    (fun _ => hΩtr) (fun _ => hΩ₁) (fun _ => hΩTop)
  have heq : ClusterVarianceDynamics.clusterVorticity (fun _ : Unit => (1 : ℝ)) (fun _ => Ω)=Ω := by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [heq] at hu
  obtain ⟨_,U,hU,_,_,_,_,_,hspeed,_⟩ := hu
  have hsAE : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod volume),
      ‖canonicalVelocity (Ω p.1) p.2‖ ≤ U := by
    rw [←Measure.restrict_univ (μ := (volume : Measure Plane)),Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp
    exact hspeed p.1 hp.1 p.2
  refine ⟨hObs.2.1,hObs.2.2.2.2,?_⟩
  exact exists_ball_collar hU hell hstar hflow hsAE htr
    (hObs.2.1.continuousOn.mono Icc_subset_uIcc) hcarrier hsep

end EulerLean.Patch.LocalEndpointCarrierPersistence
