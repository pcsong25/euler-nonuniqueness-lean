import EulerLean.Patch.NeutralPairVarianceConcentration
import EulerLean.Patch.ClusterLocalStream
import EulerLean.Patch.PrescribedExteriorTransport

/-!
# Actual neutral-pair variance from the given exterior field

Source: Section 7.2, PDF pp.80--81. The genuine transported centroid paths
and the original local smooth divergence-free exterior field construct
one actual global scalar stream, compact support/center tube and common
open time neighborhoods. None of those analytic certificates, or an
energy/variance law, is supplied as a premise. The genuine small-cost
pair-energy argument then gives the actual variance/deficit bound.

This is a positive-time stopped estimate. The actual carrier and
separation remain explicit until the simultaneous bootstrap; no full
Lemma3.3 or improved support/separation is claimed here.
-/

noncomputable section
namespace EulerLean.Patch.SourceNeutralPairVariance

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open NeutralPairCentroidDynamics
open scoped ENNReal Topology

theorem exists_constants {r ell A₀ Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hA₀ : 0 ≤ A₀) (hCinit : 0 ≤ Cinit) :
    ∃ R > 0, R < r ∧ R ≤ ell / 16 ∧ ∃ δ > 0, δ ≤ 1 ∧
      ∃ η₀ > 0, η₀ < 1 ∧ η₀ < R ∧ ∃ C > 0,
      ∀ {η T : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 < T)
    (μ : Fin 2 → ℝ → Plane → ℝ) (μ₀ : Fin 2 → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (_h1 : ∀ i, MemLp (μ₀ i) 1 volume) (_hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (_hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (_hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (_hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (_hc : ∀ i, HasCompactSupport (μ₀ i))
    (_hinit : ∀ i, variance (μ₀ i) + deficit η (μ₀ i) ≤ Cinit * η ^ 2)
    (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (_hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (_hU : 0 ≤ U) (_hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
    (_hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centroid (μ i) t) R → μ i t x = 0)
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ell ≤ ‖separation μ t‖)
    (V : ℝ → Plane → Plane)
    (_hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity strengths μ t) x + V t x)
    {S : Set (ℝ × Plane)} (_hS : IsOpen S)
    (_hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (_hdiv : ∀ p ∈ S, LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
    (_hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S)
    (A B H : ℝ → ℝ)
    (_hA : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hB : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t)
    (_hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (_hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (_hsup : ∀ t ∈ Icc (0 : ℝ) T, A t ≤ A₀)
    (_hDA : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centroid (μ i) t‖ < 2 * r →
      ‖fderiv ℝ (V t) x‖ ≤ A t)
    (_hDB : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j x, ‖x - centroid (μ j) t‖ < 2 * r →
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry V)
        (-kernel (separation μ t) + V t (centroid (μ i) t)) (t, x)‖ ≤ B t)
    (_hcross : ∀ t ∈ Icc (0 : ℝ) T,
      ‖V t (centroid (μ 0) t) - V t (centroid (μ 1) t)‖ ≤ A t * ‖separation μ t‖)
    (_hbudgeti : Integrable (NeutralPairVarianceConcentration.budget A B H)
      ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hbudget : (∫ t in 0..T, NeutralPairVarianceConcentration.budget A B H t) ≤ δ),
      ∀ t ∈ Icc (0 : ℝ) T,
        (∑ i, (variance (μ i t) + deficit η (μ i t))) ≤ C * η ^ 2 ∧
        ∀ i, 0 ≤ variance (μ i t) ∧ 0 ≤ deficit η (μ i t) := by
  obtain ⟨R, hR, hRr, hRl, δ, hδ, hδ1, η₀, hη₀, hη01, hη0R, C, hC, hVariance⟩ :=
    NeutralPairVarianceConcentration.exists_constants (show 0 < r / 4 by positivity) hell hA₀ hCinit
  refine ⟨R, hR, hRr.trans (by linarith), hRl, δ, hδ, hδ1, η₀, hη₀, hη01, hη0R, C, hC, ?_⟩
  intro η T hη hηη hT μ μ₀ u X Y hflow htransport h1 hTop hpos hheight hmass hc hinit
    hμ hu U hU hspeed hs hsep V hfield S hS hV hdiv hTube
    A B H hA hB hA0 hB0 hH0 hsup hDA hDB hcross hbudgeti hbudget
  let b := centers μ
  let ue := PrescribedExteriorTransport.velocity strengths μ V
  have hflowe := PrescribedExteriorTransport.regularLagrangianFlow_velocity hfield hflow
  have hue := PrescribedExteriorTransport.aestronglyMeasurable_velocity hfield hu
  have hspeede := PrescribedExteriorTransport.speed_velocity hfield hspeed
  have hext : NeutralPairEnergyTransport.exterior μ ue = V :=
    PrescribedExteriorTransport.exteriorField_velocity strengths μ V
  have hb (i : Fin 2) : AbsolutelyContinuousOnInterval (b i) 0 T :=
    (IntervalCentroidTransport.centroid_transport hT hflow (htransport i)
      (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) hu hU hspeed).2.1
  have hsep' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i j : Fin 2) (hne : i ≠ j) :
      ell ≤ ‖b i t - b j t‖ := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact hsep t ht
    · rw [norm_sub_rev]; exact hsep t ht
    · exact (hne rfl).elim
  have hTube' : ClusterSupportTube.tube b T (2 * r) ⊆ S := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    have hm := (ClusterSupportTube.mem_componentTube_iff b i T (2 * r) p).mp hi
    exact hTube p.1 hm.1 i p.2 hm.2
  obtain ⟨P, G, hP, hG, hGS, hTubeG, hstream⟩ :=
    ClusterLocalStream.exists_cluster_stream hT.le hr hell hrl hb hsep' hS hV hdiv hTube'
  let K := ClusterSupportTube.tube b T R
  have hK : IsCompact K := ClusterSupportTube.isCompact_tube hT.le hb
  have hKG : K ⊆ G := ClusterSupportTube.tube_subset
    (hRr.trans (by linarith : r / 4 < r)) (fun t ht i x hx =>
      hTubeG (ClusterSupportTube.mem_tube b i ht (Metric.ball_subset_closedBall hx)))
  have hsClosed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (b i t) R → μ i t x = 0 := by
    filter_upwards [hs t ht i] with x hx
    exact fun hn => hx (fun hin => hn (Metric.ball_subset_closedBall hin))
  have hbox (t : Icc (0 : ℝ) T) : ∃ J : Set ℝ, IsOpen J ∧ (t : ℝ) ∈ J ∧
      ∀ i : Fin 2, J ×ˢ Metric.ball (b i t) (2 * R) ⊆ G := by
    have hk : IsCompact (⋃ i : Fin 2, Metric.closedBall (b i t) (2 * R)) :=
      isCompact_iUnion fun _ => isCompact_closedBall _ _
    have hsection : ({(t : ℝ)} : Set ℝ) ×ˢ (⋃ i : Fin 2, Metric.closedBall (b i t) (2 * R)) ⊆ G := by
      rintro ⟨s, x⟩ ⟨hs', hx⟩
      have hst : s = t := mem_singleton_iff.mp hs'
      subst s
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hTubeG (ClusterSupportTube.mem_tube b i t.property
        (Metric.closedBall_subset_closedBall (by linarith : 2 * R ≤ r) hi))
    obtain ⟨J, hJ, htJ, hJG⟩ := ClusterLocalStream.exists_time_neighborhood hG hk hsection
    exact ⟨J, hJ, htJ, fun i p hp => hJG ⟨hp.1, mem_iUnion.mpr ⟨i, Metric.ball_subset_closedBall hp.2⟩⟩⟩
  choose J hJ htJ hJG using hbox
  let J' (t : ℝ) : Set ℝ := if ht : t ∈ Icc (0 : ℝ) T then J ⟨t, ht⟩ else univ
  have hJopen (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : IsOpen (J' t) := by
    simpa only [J', dif_pos ht] using hJ ⟨t, ht⟩
  have htJ' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : t ∈ J' t := by
    simpa only [J', dif_pos ht] using htJ ⟨t, ht⟩
  have hprod (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) :
      J' t ×ˢ Metric.ball (b i t) (2 * R) ⊆ G := by
    simpa only [J', dif_pos ht] using hJG ⟨t, ht⟩ i
  have hpoint (t : ℝ) (i : Fin 2) : NeutralPairEnergyTransport.pointVelocity μ ue t i =
      -kernel (separation μ t) + V t (centroid (μ i) t) := by
    unfold NeutralPairEnergyTransport.pointVelocity
    rw [hext]
  have hvar := hVariance hη hηη hT μ μ₀ hflowe htransport h1 hTop hpos hheight hmass hc hinit
    hμ hue hU hspeede hs hsep P hK hG hKG
    (hP.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))).contDiffOn
    (ClusterSupportTube.ae_support_tube hsClosed)
    (fun t ht i => ClusterSupportTube.centers_mem_tube b hR.le ht i)
    (by rw [hext]; exact hV.mono hGS)
    (by intro p hp; rw [hext]; exact hdiv p (hGS hp))
    (by intro p hp; rw [hext]; exact hstream p hp)
    J' hJopen htJ' hprod A B H hA hB hA0 hB0 hH0 hsup
    (by intro t ht i x hx; rw [hext]; exact hDA t ht i x (by linarith))
    (by intro t ht i j x hx; rw [hext, hpoint]; exact hDB t ht i j x (by linarith))
    (by intro t ht; rw [hext]; exact hcross t ht) hbudgeti hbudget
  intro t ht
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (hvar.2 t ht).1, (hvar.2 t ht).2⟩

end EulerLean.Patch.SourceNeutralPairVariance
