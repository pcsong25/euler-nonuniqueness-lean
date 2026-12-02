import EulerLean.Patch.MatchingSourcePhysicalGrowthC1
import EulerLean.Patch.MatchingSourceSupportRateC1
import EulerLean.Foundation.MovingBallInteriorCylinder

/-!
# Source-only original transported radius growth from C1 matching data

Source PDF pp.79--80, the actual material-rate prerequisite for (7.9).
ONE stopped radius, STRICTLY larger observation radius, core threshold
and rate constant precede every eta, physical interval, preceding age,
density, original flow and source history. The stopped radius is at
most r/4 and at most one; the given prescribed stream is never reselected.

The actual physical-growth producer is called ONCE to derive BOTH
variance concentration and original physical moment24 growth. Actual
SAME-flow centroid transport derives closed centroid continuity, which
constructs honest fixed interior 2r cylinders inside moving 3r receivers.
Spatial regularity/divergence are derived from the SAME Pe spatial slices
and matching before those fields are restricted. ONE transported rate
producer then gives a common conull set before ALL components and points.
The true source-point/Pe-point identity is proved before changing any
frozen material direction. Original preceding age spre+t is retained.

No current variance/moment bound, chosen cylinder, phase, scalar/radius
jet, desired rate/law, Pe time jet or endpoint material derivative is an
input. Actual source budget, initial quadratic/height/raw moment24 data,
stopped carriers and geometry remain genuine inputs. This leaf does NOT
assert label AC, a support-maximum Dini law, scalar comparison, support
improvement, simultaneous stopped existence or the main theorem.
-/

noncomputable section
namespace EulerLean.Patch.MatchingSourceRadiusGrowthC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open MaterialStreamHessian AdaptedParameterScalar SupportRadiusMaterialRate AdaptedRateDecomposition
open scoped ENNReal Topology

private theorem spatial_properties {P : Plane → ℝ} {V : Plane → Plane} {S : Set Plane}
    (hS : IsOpen S) (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hmatch : ∀ x ∈ S, perp (gradient P x) = V x) :
    ContDiffOn ℝ (⊤ : ℕ∞) V S ∧
      ∀ x ∈ S, LinearMap.trace ℝ Plane (fderiv ℝ V x).toLinearMap = 0 := by
  have hEq : EqOn (ConvectionIntegration.streamTest P) V S := hmatch
  refine ⟨(ConvectionIntegration.contDiff_streamTest hP).contDiffOn.congr
    (fun x hx => (hmatch x hx).symm), ?_⟩
  intro x hx
  have he : V =ᶠ[𝓝 x] ConvectionIntegration.streamTest P := by
    filter_upwards [hS.mem_nhds hx] with y hy
    exact (hEq hy).symm
  rw [he.fderiv_eq]
  exact ConvectionIntegration.trace_fderiv_streamTest hP x

theorem exists_constants {ι : Type*} [Fintype ι] [LinearOrder ι]
    {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ R > 0, R ≤ r / 4 ∧ R ≤ ell / 32 ∧ R ≤ 1 ∧
      ∃ Rrate : ℝ, R < Rrate ∧ Rrate ≤ r / 2 ∧ Rrate ≤ ell / 32 ∧
      ∃ η₀ > 0, η₀ < 1 ∧ η₀ < r ∧ ∃ C > 0,
      ∀ {η T : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 < T)
        (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
        (_hε : ∀ i, ε i ^ 2 = 1) (_hεsum : ∑ i, ε i = 0)
        {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
        (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
        (_h1 : ∀ i, MemLp (μ₀ i) 1 volume) (_hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
        (_hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
        (_hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
        (_hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (_hc : ∀ i, HasCompactSupport (μ₀ i))
        (_hinit : ∀ i, variance (μ₀ i) + deficit η (μ₀ i) ≤ Cinit * η ^ 2)
        {spre : ℝ} (_hpre : 0 ≤ spre) (_htime : spre + T ≤ η ^ (-1 / 2 : ℝ))
        (_hinit24 : ∀ i, (∫ x : Plane, μ₀ i x * ‖x - (∫ y : Plane, μ₀ i y • y)‖ ^ 24) ≤
          Cinit * (η * (1 + spre)) ^ 8)
        (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
          (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
        (_hu : AEStronglyMeasurable (Function.uncurry u)
          (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
        {U : ℝ} (_hU : 0 ≤ U) (_hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
        (_hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0)
        (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ell ≤ ‖centers μ i t - centers μ j t‖)
        (P : ℝ × Plane → ℝ) (_hP : Continuous P)
        (_hPSlice : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t, x)))
        (_hDP : Continuous (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1, x)) p.2))
        (_hV : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
          {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)})
        (_hG : ∀ i, ContDiffOn ℝ 1
          (spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)))
          {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)})
        (_hmatch : ∀ i t, t ∈ Icc (0 : ℝ) T → ∀ x ∈ Metric.ball (centers μ i t) (3*r),
          perp (gradient (fun z => P (t, z)) x) = ClusterVarianceDynamics.exteriorField ε μ u t x)
        (A B H : ℝ → ℝ) (c a : ℝ → Plane) {Ω : ℝ → ℝ}
        (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
        (_hAm : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hBm : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hHm : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hWm : AEStronglyMeasurable (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ))
          ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) (_hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
        (_hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
        (_hsup : ∀ t ∈ Icc (0 : ℝ) T, A t + |Ω t| ≤ C0)
        (_hDA : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centers μ i t‖ < 2*r →
          ‖spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t,x)‖ ≤ A t)
        (_hDB : ∀ t ∈ Ioo (0 : ℝ) T, ∀ i j x, ‖x - centers μ j t‖ < 2*r →
          ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
            (PrescribedExteriorTransport.sourcePointVelocity ε (centers μ)
              (ClusterVarianceDynamics.exteriorField ε μ u) t i) (t,x)‖ ≤ B t)
        (_hDH : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x, ‖x - centers μ j t‖ < 2*r →
          ‖spatialHessian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t,x)‖ ≤ H t)
        (_hBudgetI : Integrable (RotationCost.budget A B H
          (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) Ω)
          ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hBudget : (∫ t in 0..T, RotationCost.budget A B H
          (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) Ω t) ≤ C0),
        ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ (i : ι) (y : Plane),
          let α := parameterPath (centers μ) (TransportedSupportRadiusRate.angle Ω) Ω
          let ρ := physicalRadius ε i P (α t, framePoint i (α t) y)
          Real.exp 1 * η ≤ ρ → ‖y‖ < Rrate →
          let k := ActualAdaptedTimeCost.cost η (A t) (B t) (H t)
            (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t) (Ω t) (deriv Ω t)
          ContDiffAt ℝ 1 (physicalRadius ε i P) (α t, framePoint i (α t) y) ∧
            |fderiv ℝ (physicalRadius ε i P) (α t, framePoint i (α t) y)
              (deriv α t, u t (framePoint i (α t) y))| ≤
              C * (η / ρ ^ 2 + η ^ 3 * (1 + (spre + t)) ^ 4 / ρ ^ 12 +
                η ^ 2 * (1 + H t) + k * ρ ^ 3) := by
  let Cvar := VarianceConcentration.boundConstant (Fintype.card ι) ell C0 Cinit
  have hCvar : 0 ≤ Cvar := VarianceConcentration.boundConstant_nonneg (Nat.cast_nonneg _) hell hC0 hCinit
  obtain ⟨Rg,hRg,hRghalf,hRgell,hRg1,η₀,hη₀,hη01,hη0r,Cm,hCm,hGrowth⟩ :=
    MatchingSourcePhysicalGrowthC1.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  obtain ⟨Rrate,hRrate,hRateHalf,hRateEll,C,hC,hRate⟩ :=
    MatchingSourceSupportRateC1.transported_source_uniform_bound (ι := ι)
      hell hr hrl hC0 hC0 hCvar hCm.le
  let R := min (Rg / 2) (Rrate / 2)
  have hR : 0 < R := lt_min (half_pos hRg) (half_pos hRrate)
  have hRRg : R ≤ Rg := (min_le_left _ _).trans (half_le_self hRg.le)
  have hRquarter : R ≤ r / 4 := by
    have hh : R ≤ Rg / 2 := min_le_left _ _
    linarith only [hh,hRghalf]
  have hRRate : R < Rrate := (min_le_right _ _).trans_lt (half_lt_self hRrate)
  refine ⟨R,hR,hRquarter,hRRg.trans hRgell,hRRg.trans hRg1,
    Rrate,hRRate,hRateHalf,hRateEll,η₀,hη₀,hη01,hη0r,C,hC,?_⟩
  intro η T hη hηη hT ε μ μ₀ hε hεsum u X Y hflow htransport h1 hTop hpos hheight hmass hc
    hinit spre hpre htime hinit24 hμ hu U hU hspeed hs hsep P hP hPSlice hDP hV hG hmatch
    A B H c a Ω hΩ hAm hBm hHm hWm hA0 hB0 hH0 hsup hDA hDB hDH hBudgetI hBudget
  have hRr : R < r := (hRRg.trans hRghalf).trans_lt (half_lt_self hr)
  have hsGrow (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) Rg → μ i t x = 0 := by
    filter_upwards [hs t ht i] with x hx
    exact fun hout => hx (fun hin => hout (Metric.closedBall_subset_closedBall hRRg hin))
  have hActual := hGrowth hη hηη hT ε μ μ₀ hε hεsum hflow htransport h1 hTop hpos hheight hmass hc
    hinit hpre htime hinit24 hμ hu hU hspeed hsGrow hsep P hP hPSlice hDP hV hG hmatch
    A B H c a hΩ hAm hBm hHm hWm hA0 hB0 hH0 hsup hDA hDB hDH hBudgetI hBudget
  have hcent (i : ι) := IntervalCentroidTransport.centroid_transport hT hflow (htransport i)
    (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) hu hU hspeed
  have hbC (i : ι) : ContinuousOn (centers μ i) (Icc (0 : ℝ) T) :=
    (hcent i).2.1.continuousOn.mono Icc_subset_uIcc
  have hCyl := fun t (ht : t ∈ Ioo (0 : ℝ) T) i =>
    MovingBallInteriorCylinder.exists_two_three (hbC i) ht hr
  choose J hJo htJ hJS hJT using hCyl
  let J' : ℝ → ι → Set ℝ := fun t i => if ht : t ∈ Ioo (0 : ℝ) T then J t ht i else ∅
  have hJE (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : J' t = J t ht := by
    funext i
    simp only [J', dif_pos ht]
  have hSpatial (i : ι) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :=
    spatial_properties Metric.isOpen_ball (hPSlice t) (hmatch i t ht)
  have hVC (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (i : ι) :
      ContDiffOn ℝ 1 (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (J' t i ×ˢ Metric.ball (centers μ i t) (2*r)) := by
    rw [hJE t ht]
    exact (hV i).mono (hJT t ht i)
  have hGC (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (i : ι) :
      ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)))
        (J' t i ×ˢ Metric.ball (centers μ i t) (2*r)) := by
    rw [hJE t ht]
    exact (hG i).mono (hJT t ht i)
  have hSC (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (i : ι) (s : ℝ) (hsJ : s ∈ J' t i) :
      ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u s)
        (Metric.ball (centers μ i t) (2*r)) := by
    rw [hJE t ht] at hsJ
    exact (hSpatial i s (Ioo_subset_Icc_self (hJS t ht i hsJ))).1.mono
      (fun x hx => (hJT t ht i (show (s,x) ∈ J t ht i ×ˢ Metric.ball (centers μ i t) (2*r) from ⟨hsJ,hx⟩)).2)
  have hDC (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (i : ι) (s : ℝ) (hsJ : s ∈ J' t i)
      (x : Plane) (hx : x ∈ Metric.ball (centers μ i t) (2*r)) :
      LinearMap.trace ℝ Plane (spatialJacobian
        (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (s,x)).toLinearMap = 0 := by
    rw [hJE t ht] at hsJ
    exact (hSpatial i s (Ioo_subset_Icc_self (hJS t ht i hsJ))).2 x (hJT t ht i (show (s,x) ∈ J t ht i ×ˢ Metric.ball (centers μ i t) (2*r) from ⟨hsJ,hx⟩)).2
  have hMC (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (i : ι) (s : ℝ) (hsJ : s ∈ J' t i)
      (x : Plane) (hx : x ∈ Metric.ball (centers μ i t) (2*r)) :
      perp (gradient (fun z => P (s,z)) x) = ClusterVarianceDynamics.exteriorField ε μ u s x := by
    rw [hJE t ht] at hsJ
    exact hmatch i s (Ioo_subset_Icc_self (hJS t ht i hsJ)) x (hJT t ht i (show (s,x) ∈ J t ht i ×ˢ Metric.ball (centers μ i t) (2*r) from ⟨hsJ,hx⟩)).2
  have hsr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (centroid (μ i) t) r → μ i t x = 0 := by
    filter_upwards [hs t ht i] with x hx
    exact fun hout => hx (fun hin => hout (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hin).trans_lt hRr)))
  have hεabs (i : ι) : |ε i| = 1 := by
    have hh : |ε i| ^ 2 = 1 := by simpa only [sq_abs] using hε i
    nlinarith [abs_nonneg (ε i)]
  have hPoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      PointEnergyVelocity.pointVelocity ε (centers μ) P t =
        PrescribedExteriorTransport.sourcePointVelocity ε (centers μ)
          (ClusterVarianceDynamics.exteriorField ε μ u) t :=
    PrescribedExteriorTransport.pointVelocity_eq_source ε (centers μ) P
      (ClusterVarianceDynamics.exteriorField ε μ u) t
      (fun i => hmatch i t ht _ (Metric.mem_ball_self (by positivity)))
  have hBPe (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (i j : ι) (x : Plane)
      (hx : ‖x - centers μ j t‖ < 2*r) :
      ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (PointEnergyVelocity.pointVelocity ε (centers μ) P t i) (t,x)‖ ≤ B t := by
    rw [hPoint t (Ioo_subset_Icc_self ht)]
    exact hDB t ht i j x hx
  exact hRate hη hT hpre ε μ μ₀ u X Y hflow htransport hεabs h1 hTop hpos hheight hmass hc hμ hu
    U hU hspeed P c a Ω A B H hΩ hA0
    (fun t ht => by linarith [hsup t ht, abs_nonneg (Ω t)]) hB0 hH0
    (fun t ht => by linarith [hsup t ht,hA0 t ht]) hsr
    (fun t ht i j hij => hsep t ht i j hij.symm)
    (fun t ht => (hActual.1 t ht).2.1)
    (fun t ht i => by simpa only [centers,CorrectedEnergyStatic.center,centroid,add_assoc] using
      (hActual.2 i t ht).2.2) J'
    (fun t ht => by rw [hJE t ht];exact hJo t ht)
    (fun t ht => by rw [hJE t ht];exact htJ t ht)
    hVC hGC hSC hDC hPSlice hMC
    (fun t ht => hDA t (Ioo_subset_Icc_self ht)) hBPe
    (fun t ht => hDH t (Ioo_subset_Icc_self ht))

end EulerLean.Patch.MatchingSourceRadiusGrowthC1
