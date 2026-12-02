import EulerLean.Patch.SourceMeanPhysicalMomentGrowth
import EulerLean.Patch.SourceVarianceConcentration
import EulerLean.Patch.TransportedSupportRadiusRate

/-!
# The actual source support rate from the prescribed exterior field

Source: (7.9), PDF pp.79--80. Constants and TWO radii precede all data:
the stopped support radius is strictly smaller than the observation
radius. Actual concentration and physical moment growth discharge the
variance and moment inputs of the transported radius estimate. A genuine
smooth scalar stream is constructed from the given exterior field on
the closed moving r tubes, using analytic radius r/2. The same physical
flow and densities are retained by the proved velocity extension.

The frame is the literal arithmetic mean of the transported centroids
and its literal derivative. Its defect measurability is derived from the
actual flow; the final cost uses the prescribed field and selected A(t).
The scalar is fixed before the common conull set of times and ALL points.
Stopped support, initial source bounds and the genuine source budget
remain hypotheses. No maximum derivative, improved support or full
Lemma3.2 conclusion is asserted.
-/

noncomputable section
namespace EulerLean.Patch.SourceGivenExteriorSupportRate

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open AdaptedRadius AdaptedTimeDerivative MaterialStreamHessian AdaptedParameterScalar
  SupportRadiusMaterialRate AdaptedRateDecomposition
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem exists_constants {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ R > 0, R ≤ r / 4 ∧ R ≤ 1 ∧ ∃ Rrate : ℝ, R < Rrate ∧
      Rrate ≤ r / 4 ∧ Rrate ≤ ell / 32 ∧ ∃ η₀ > 0, η₀ < 1 ∧ ∃ C > 0,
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
    (A B H : ℝ → ℝ) {Ω : ℝ → ℝ}
    (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (_hA : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T))) (_hB : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hH : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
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
      (fun t => (PrescribedExteriorTransport.sourceDefect ε μ V
        (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t : ℝ)) Ω)
        ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hbudget : (∫ t in 0..T, RotationCost.budget A B H
      (fun t => (PrescribedExteriorTransport.sourceDefect ε μ V
        (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t : ℝ)) Ω t) ≤ C0),
      ∃ P : ℝ × Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) P ∧
        ∃ G : Set (ℝ × Plane), IsOpen G ∧ G ⊆ S ∧
          ClusterSupportTube.tube (centers μ) T r ⊆ G ∧
          (∀ p ∈ G, perp (gradient (fun x => P (p.1, x)) p.2) = V p.1 p.2) ∧
          ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ (i : ι) (y : Plane),
            let a := parameterPath (centers μ) (TransportedSupportRadiusRate.angle Ω) Ω
            let ρ := physicalRadius ε i P (a t, framePoint i (a t) y)
            Real.exp 1 * η ≤ ρ → ‖y‖ < Rrate →
            let k := ActualAdaptedTimeCost.cost η (A t) (B t) (H t)
              (PrescribedExteriorTransport.sourceDefect ε μ V
                (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t)
              (Ω t) (deriv Ω t)
            ContDiffAt ℝ 1 (physicalRadius ε i P) (a t, framePoint i (a t) y) ∧
              |fderiv ℝ (physicalRadius ε i P) (a t, framePoint i (a t) y)
                (deriv a t, u t (framePoint i (a t) y))| ≤
                C * (η / ρ ^ 2 + η ^ 3 * (1 + (spre + t)) ^ 4 / ρ ^ 12 +
                  η ^ 2 * (1 + H t) + k * ρ ^ 3) := by
  have hrl' : r / 2 ≤ ell / 16 := by linarith
  obtain ⟨Rm, hRm, hRmr, hRm1, ηm, hηm, hηm1, Cm, hCm, hMoment⟩ :=
    SourceMeanPhysicalMomentGrowth.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  obtain ⟨ηv, hηv, hηv1, _, hVariance⟩ :=
    SourceVarianceConcentration.exists_core_threshold (ι := ι) (half_pos hr) hell hrl' hC0 hCinit
  let Cvar := VarianceConcentration.boundConstant (Fintype.card ι) ell C0 Cinit
  have hCvar : 0 ≤ Cvar := VarianceConcentration.boundConstant_nonneg
    (Nat.cast_nonneg _) hell hC0 hCinit
  obtain ⟨Rrate, hRrate, hRr, hRell, C, hC, hRate⟩ :=
    TransportedSupportRadiusRate.source_uniform_bound (ι := ι) hell (half_pos hr) hrl'
      hC0 hC0 hCvar hCm.le
  let R := min Rm (Rrate / 2)
  have hR : 0 < R := lt_min hRm (half_pos hRrate)
  have hRlt : R < Rrate := (min_le_right _ _).trans_lt (by linarith)
  have hRsmall : R < r / 2 := by dsimp only [R]; linarith [min_le_right Rm (Rrate / 2)]
  let η₀ := min ηm ηv
  refine ⟨R, hR, (min_le_left _ _).trans hRmr, (min_le_left _ _).trans hRm1,
    Rrate, hRlt, by linarith, hRell, η₀, lt_min hηm hηv,
    (min_le_left _ _).trans_lt hηm1, C, hC, ?_⟩
  intro η T spre hη hηη hT hpre htime ε μ μ₀ hε hεsum u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hμ hu U hU hspeed hs hsep
    V hfield S hS hV hdiv hTube A B H Ω hΩ hA hB hH
    hA0 hB0 hH0 hsup hDA hDB hDH hbudgeti hbudget
  have hηηm : η < ηm := hηη.trans_le (min_le_left _ _)
  have hηηv : η < ηv := hηη.trans_le (min_le_right _ _)
  have hsMoment (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) Rm → μ i t x = 0 := by
    filter_upwards [hs t ht i] with x hx
    exact fun hn => hx (fun hin => hn (Metric.closedBall_subset_closedBall (min_le_left _ _) hin))
  have hmom := hMoment hη hηηm hT hpre htime ε μ μ₀ hε hεsum hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hμ hu hU hspeed hsMoment hsep
    V hfield hS hV hdiv hTube A B H hΩ hA hB hH hA0 hB0 hH0 hsup hDA hDB hDH hbudgeti hbudget
  let b := centers μ
  let c := SourceMeanCenter.center μ
  let vframe := deriv c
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
      (fun t ht i j hij => hsep t ht i j hij.symm) hS hV hdiv hTube'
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
  have hgraph (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) : (t, b i t) ∈ S :=
    hTube t ht i _ (Metric.mem_closedBall_self (by linarith))
  have hmean := SourceMeanCenter.transported_source_data ε hT hell hflow htransport
    (fun i => memLp_one_iff_integrable.mp (h1 i)) hc hμ hu hU hspeed hsep hΩ hS hV hgraph
  have hW' := PrescribedExteriorTransport.aestronglyMeasurable_defectBound ε μ P V c vframe Ω
    hcenter hmean.2.2.2.aestronglyMeasurable
  have hbudgeti' := (PrescribedExteriorTransport.integrable_budget_iff_source ε μ P V c vframe Ω A B H hcenter).mpr hbudgeti
  have hbudget' : (∫ t in 0..T, RotationCost.budget A B H
      (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c vframe Ω t : ℝ)) Ω t) ≤ C0 := by
    rw [PrescribedExteriorTransport.integral_budget_eq_source ε μ P V c vframe Ω A B H hT.le hcenter]
    exact hbudget
  have hVlocal (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ ue))
        (J' t i ×ˢ Metric.ball (b i t) (2 * (r / 2))) := by
    rw [hext]
    exact hV.mono ((hprod t ht i).trans hGS)
  have hPlocal (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) (s : ℝ) (_ : s ∈ J' t i)
      (x : Plane) (_ : x ∈ Metric.ball (b i t) (2 * (r / 2))) : ContDiffAt ℝ 3 P (s, x) :=
    (hP.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))).contDiffAt
  have hstreamLocal (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) (s : ℝ) (hs' : s ∈ J' t i)
      (x : Plane) (hx : x ∈ Metric.ball (b i t) (2 * (r / 2))) :
      perp (gradient (fun z => P (s, z)) x) = ClusterVarianceDynamics.exteriorField ε μ ue s x := by
    rw [hext]
    exact hstream (s, x) (hprod t ht i ⟨hs', hx⟩)
  have hAlocal (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) (x : Plane)
      (hx : ‖x - b i t‖ < 2 * (r / 2)) :
      ‖spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ ue)) (t, x)‖ ≤ A t := by
    rw [hext]
    apply hDA t ht i x
    exact Metric.mem_ball.mpr (by simpa only [dist_eq_norm, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hx)
  have hBlocal (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) (x : Plane)
      (hx : ‖x - b i t‖ < 2 * (r / 2)) :
      ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ ue))
        (PointEnergyVelocity.pointVelocity ε b P t i) (t, x)‖ ≤ B t := by
    rw [hext, hpoint t ht]
    exact hDB t ht i x (by linarith)
  have hvariance := hVariance hη hηηv hT hR hRsmall ε μ μ₀ hε hεsum hflowe htransport
    h1 hTop hpos hheight hmass hc hinit hμ hue hU hspeede hs hsep P J' hJopen htJ'
    hVlocal (by
      intro t ht i s hs' x hx
      rw [hext]
      exact hdiv (s, x) (hGS (hprod t ht i ⟨hs', hx⟩))) hPlocal hstreamLocal
    A B H c vframe hΩ hA hB hH hW' hA0 hB0
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hH0 t ht) hsup
    (by
      intro t ht i x hx
      apply hAlocal t ht i x
      simpa only [Metric.mem_ball, dist_eq_norm] using hx) hBlocal hbudgeti' hbudget'
  have hsHalf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (b i t) (r / 2) → μ i t x = 0 := by
    filter_upwards [hs t ht i] with x hx
    exact fun hn => hx (fun hin => hn (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hin).trans_lt hRsmall)))
  have hεabs (i : ι) : |ε i| = 1 := by
    rcases sq_eq_one_iff.mp (hε i) with hi | hi <;> simp only [hi, abs_one, abs_neg]
  have hrate := hRate hη hT hpre ε μ μ₀ ue X Y hflowe htransport hεabs
    h1 hTop hpos hheight hmass hc hμ hue U hU hspeede P c vframe Ω A B H hΩ hA0
    (fun t ht => (le_add_of_nonneg_right (abs_nonneg _)).trans (hsup t ht)) hB0 hH0
    (fun t ht => (le_add_of_nonneg_left (hA0 t ht)).trans (hsup t ht)) hsHalf hsep
    (fun t ht => (hvariance t ht).2.1)
    (fun t ht i => by
      simpa only [centers, CorrectedEnergyStatic.center, centroid, add_assoc] using (hmom i t ht).2.2)
    J' hJopen htJ' hVlocal hPlocal hstreamLocal hAlocal hBlocal (by
      intro t ht i x hx
      rw [hext]
      exact hDH t ht i x (by
        simpa only [centers, CorrectedEnergyStatic.center, centroid,
          mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hx))
  refine ⟨P, hP, G, hG, hGS, hTubeG, hstream, ?_⟩
  filter_upwards [hrate, ae_restrict_mem measurableSet_Ioo] with t ht htm
  intro i y
  have hti := ht i y
  have hphysical : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self htm
  dsimp only [ue] at hti
  rw [PrescribedExteriorTransport.velocity_eq_on hfield hphysical,
    PrescribedExteriorTransport.defectBound_eq_source ε μ P V c vframe Ω t (hcenter t hphysical)] at hti
  exact hti

end EulerLean.Patch.SourceGivenExteriorSupportRate
