import EulerLean.Patch.SourcePhysicalMomentGrowth
import EulerLean.Patch.ClusterLocalStream
import EulerLean.Patch.PrescribedExteriorTransport

/-!
# Physical moment growth from the prescribed exterior field

Source: the local exterior-field assumptions and (7.8). One analytic
radius, core threshold and growth constant precede ALL transported data
and the auxiliary scalar. A true global smooth scalar is constructed from
the original field near the closed moving r tubes, using fixed-base local
primitives. Analysis uses radius r/2. The actual velocity is extended by
its prescribed canonical-plus-exterior formula outside physical time;
this retains the SAME flow, inverse maps, densities and transport inside.
Literal point velocities and the actual finite source budget are preserved.
No scalar stream, stream jet, moment law or growth bound is assumed.
-/

noncomputable section
namespace EulerLean.Patch.SourceGivenExteriorMomentGrowth

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open AdaptedRadius AdaptedTimeDerivative MaterialStreamHessian
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem exists_constants {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ R > 0, R ≤ r / 4 ∧ R ≤ 1 ∧ ∃ η₀ > 0, η₀ < 1 ∧ ∃ C > 0,
      ∀ {η T spre : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 < T)
        (_hpre : 0 ≤ spre) (_htime : spre + T ≤ η ^ (-1 / 2 : ℝ))
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    (_hε : ∀ i, ε i ^ 2 = 1) (_hεsum : ∑ i, ε i = 0)
    {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (_h1 : ∀ i, MemLp (μ₀ i) 1 volume) (_hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (_hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (_hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (_hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (_hc : ∀ i, HasCompactSupport (μ₀ i))
    (_hinit : ∀ i, variance (μ₀ i) + deficit η (μ₀ i) ≤ Cinit * η ^ 2)
    (_hinit24 : ∀ i, (∫ x : Plane, μ₀ i x * ‖x - (∫ y : Plane, μ₀ i y • y)‖ ^ 24) ≤
      Cinit * (η * (1 + spre)) ^ 8)
    (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i)) (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (_hu : AEStronglyMeasurable (Function.uncurry u) (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (_hU : 0 ≤ U) (_hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (_hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0)
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (V : ℝ → Plane → Plane) (_hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V t x)
    {S : Set (ℝ × Plane)} (_hS : IsOpen S)
    (_hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (_hdiv : ∀ p ∈ S, LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
    (_hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S)
    (A B H : ℝ → ℝ) (c a : ℝ → Plane) {Ω : ℝ → ℝ}
    (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (_hA : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T))) (_hB : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hH : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hW : AEStronglyMeasurable (fun t => (PrescribedExteriorTransport.sourceDefect ε μ V c a Ω t : ℝ)) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) (_hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (_hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (_hsup : ∀ t ∈ Icc (0 : ℝ) T, A t + |Ω t| ≤ C0)
    (_hDA : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.ball (centers μ i t) r →
      ‖fderiv ℝ (V t) x‖ ≤ A t)
    (_hDB : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centers μ i t‖ < r →
      ‖MaterialStreamHessian.materialJacobian
        (Function.uncurry V)
        (PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) V t i) (t, x)‖ ≤ B t)
    (_hDH : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centers μ i t‖ < r →
      ‖MaterialStreamHessian.spatialHessian
        (Function.uncurry V) (t, x)‖ ≤ H t)
    (_hbudgeti : Integrable (RotationCost.budget A B H
      (fun t => (PrescribedExteriorTransport.sourceDefect ε μ V c a Ω t : ℝ)) Ω) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hbudget : (∫ t in 0..T, RotationCost.budget A B H
      (fun t => (PrescribedExteriorTransport.sourceDefect ε μ V c a Ω t : ℝ)) Ω t) ≤ C0),
      ∀ i, ∀ t ∈ Icc (0 : ℝ) T,
        Integrable (fun x : Plane => μ i t x * ‖x - centers μ i t‖ ^ 24) volume ∧
        0 ≤ (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ∧
        (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ≤ C * (η * (1 + spre + t)) ^ 8 := by
  have hrl' : r / 2 ≤ ell / 16 := by linarith
  obtain ⟨R, hR, hRhalf, hR1, η₀, hη₀, hη01, C, hC, hGrowth⟩ :=
    SourcePhysicalMomentGrowth.exists_constants (ι := ι) (half_pos hr) hell hrl' hC0 hCinit
  refine ⟨R, hR, by linarith, hR1, η₀, hη₀, hη01, C, hC, ?_⟩
  intro η T spre hη hηη hT hpre htime ε μ μ₀ hε hεsum u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hμ hu U hU hspeed hs hsep
    V hfield S hS hV hdiv hTube A B H c a Ω hΩ hA hB hH hW
    hA0 hB0 hH0 hsup hDA hDB hDH hbudgeti hbudget
  let b := centers μ
  let ue := PrescribedExteriorTransport.velocity ε μ V
  have hflowe := PrescribedExteriorTransport.regularLagrangianFlow_velocity hfield hflow
  have hue := PrescribedExteriorTransport.aestronglyMeasurable_velocity hfield hu
  have hspeede := PrescribedExteriorTransport.speed_velocity hfield hspeed
  have hext : ClusterVarianceDynamics.exteriorField ε μ ue = V :=
    PrescribedExteriorTransport.exteriorField_velocity ε μ V
  have hb (i : ι) : AbsolutelyContinuousOnInterval (b i) 0 T :=
    (IntervalCentroidTransport.centroid_transport hT hflow (htransport i)
      (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) hu hU hspeed).2.1
  have hTube' : ClusterSupportTube.tube b T (2 * r) ⊆ S := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    have hm := (ClusterSupportTube.mem_componentTube_iff b i T (2 * r) p).mp hi
    exact hTube p.1 hm.1 i p.2 hm.2
  obtain ⟨P, G, hP, hG, hGS, hTubeG, hstream⟩ :=
    ClusterLocalStream.exists_cluster_stream hT.le hr hell hrl hb
      (fun t ht i j hij => hsep t ht i j hij.symm)
      hS hV hdiv hTube'
  have hbox (t : Icc (0 : ℝ) T) (i : ι) : ∃ J : Set ℝ, IsOpen J ∧ (t : ℝ) ∈ J ∧
      J ×ˢ Metric.closedBall (b i t) r ⊆ G := by
    apply ClusterLocalStream.exists_time_neighborhood hG (isCompact_closedBall _ _)
    rintro ⟨s, x⟩ ⟨hs', hx⟩
    have he : s = t := mem_singleton_iff.mp hs'
    subst s
    exact hTubeG (ClusterSupportTube.mem_tube b i t.property hx)
  choose J hJ htJ hJG using hbox
  let J' := fun t : ℝ => if ht : t ∈ Icc (0 : ℝ) T then J ⟨t, ht⟩ else fun _ : ι => Set.univ
  have hJopen (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) : IsOpen (J' t i) := by
    simpa only [J', dif_pos ht] using hJ ⟨t, ht⟩ i
  have htJ' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) : t ∈ J' t i := by
    simpa only [J', dif_pos ht] using htJ ⟨t, ht⟩ i
  have hprod (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      J' t i ×ˢ Metric.ball (b i t) (2 * (r / 2)) ⊆ G := by
    rintro ⟨s, x⟩ ⟨hs', hx⟩
    apply hJG ⟨t, ht⟩ i
    refine ⟨by simpa only [J', dif_pos ht] using hs', ?_⟩
    exact Metric.ball_subset_closedBall (by simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hx)
  have hcenter (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      perp (gradient (fun x => P (t, x)) (b i t)) = V t (b i t) :=
    hstream _ (hTubeG (ClusterSupportTube.centers_mem_tube b hr.le ht i))
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      PointEnergyVelocity.pointVelocity ε b P t = PrescribedExteriorTransport.sourcePointVelocity ε b V t :=
    PrescribedExteriorTransport.pointVelocity_eq_source ε b P V t (hcenter t ht)
  have hW' := PrescribedExteriorTransport.aestronglyMeasurable_defectBound ε μ P V c a Ω hcenter hW
  have hbudgeti' := (PrescribedExteriorTransport.integrable_budget_iff_source ε μ P V c a Ω A B H hcenter).mpr hbudgeti
  have hbudget' : (∫ t in 0..T, RotationCost.budget A B H
      (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) Ω t) ≤ C0 := by
    rw [PrescribedExteriorTransport.integral_budget_eq_source ε μ P V c a Ω A B H hT.le hcenter]
    exact hbudget
  refine hGrowth hη hηη hT hpre htime ε μ μ₀ hε hεsum hflowe htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hμ hue hU hspeede hs hsep
    P J' hJopen htJ' ?_ ?_ ?_ ?_ A B H c a hΩ hA hB hH hW'
    hA0 hB0 hH0 hsup ?_ ?_ ?_ hbudgeti' hbudget'
  · intro t ht i
    rw [hext]
    exact hV.mono ((hprod t ht i).trans hGS)
  · intro t ht i s hs' x hx
    rw [hext]
    exact hdiv (s, x) (hGS (hprod t ht i ⟨hs', hx⟩))
  · intro t ht i s hs' x hx
    exact (hP.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))).contDiffAt
  · intro t ht i s hs' x hx
    rw [hext]
    exact hstream (s, x) (hprod t ht i ⟨hs', hx⟩)
  · intro t ht i x hx
    rw [hext]
    apply hDA t ht i x
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hx
  · intro t ht i x hx
    rw [hext, hpoint t ht]
    exact hDB t ht i x (by linarith)
  · intro t ht i x hx
    rw [hext]
    exact hDH t ht i x (by linarith)

end EulerLean.Patch.SourceGivenExteriorMomentGrowth
