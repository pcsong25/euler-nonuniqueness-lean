import EulerLean.Patch.GivenExteriorPhysicalGrowthC1
import EulerLean.Patch.GivenExteriorUnstoppedSupportC1
import EulerLean.Patch.SourceMeanCenterC0

/-!
# Full positive-time source concentration from actual C1 exterior data

Source PDF pp.24,76--80. ONE threshold and one constant precede every
scale, positive physical interval, preceding elapsed age, original
transported family and history. The literal exterior removes the WHOLE
modeled signed cluster. Closed field/gradient continuity and spatial
smoothness/divergence, interior velocity/gradient C1 and genuine source
caps/budget are the honest exterior inputs. Independent frozen-index /
receiving-ball material B is used ONLY on the OPEN time interval.

The actual arithmetic mean and its literal derivative determine the
source frame. Original transport first derives its AC, derivative L1
and genuine source-defect measurability/integrability. Un-stopped support
then gives the SAME original density's carrier. A fixed scalar threshold
puts that derived carrier inside the physical moment producer's radius,
so its original variance/deficit and physical24 conclusions apply ONCE.
The two auxiliary stream choices are not identified; only their original
physical estimates for this SAME flow/density are used.

Actual current rows, weighted integrability and true centroid transport
precede the internal/exterior averaging identities. Spatial C2 comes
from the original CLOSED-time spatial slices, with no temporal infinity
or endpoint material jet. No Pe, future carrier, current variance/moment,
phase, desired rate/law, defect certificate or numerical-bound-to-L1
inference is supplied. This estimates an honest given family; it does
not construct simultaneous geometry or a finite instability family.
The zero-length interval extension is a separate consumer.
-/

noncomputable section
namespace EulerLean.Patch.GivenExteriorFullConcentrationC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open MaterialStreamHessian
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem exists_constants {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ η₀ > 0, η₀ < 1 ∧ ∃ C ≥ 1,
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
        (_hinitSupport : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (∫ y : Plane, μ₀ i y • y)
            (Cinit * SupportScale.polynomialRadius η spre) → μ₀ i x = 0)
        (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
          (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
        (_hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) T ×ˢ univ))
        {U Ao Co : ℝ} (_hU : 0 ≤ U) (_hAo : 0 < Ao) (_hCo : 0 ≤ Co)
        (_hRange : 1 + 2*U*T ≤ Ao)
        (_hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
        (_hmod : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x-y‖ ≤ Ao →
          ‖u t x-u t y‖ ≤ Co * Osgood.osgoodModulus Ao ‖x-y‖)
        (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ell ≤ ‖centers μ i t - centers μ j t‖)
        (_hVC : ∀ i, ContinuousOn (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
          {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (4*r)})
        (_hVSlice : ∀ i t, t ∈ Icc (0 : ℝ) T →
          ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u t)
            (Metric.ball (centers μ i t) (4*r)))
        (_hGC : ∀ i, ContinuousOn
          (fun p : ℝ × Plane => fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u p.1) p.2)
          {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (4*r)})
        (_hDiv : ∀ i t, t ∈ Icc (0 : ℝ) T → ∀ x ∈ Metric.ball (centers μ i t) (4*r),
          LinearMap.trace ℝ Plane (fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u t) x).toLinearMap = 0)
        (_hV : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
          {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)})
        (_hG : ∀ i, ContDiffOn ℝ 1
          (spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)))
          {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)})
        (A B H : ℝ → ℝ) {Ω : ℝ → ℝ}
        (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
        (_hAm : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hBm : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hHm : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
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
          (fun t => (PrescribedExteriorTransport.sourceDefect ε μ (ClusterVarianceDynamics.exteriorField ε μ u) (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t : ℝ)) Ω)
          ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hBudget : (∫ t in 0..T, RotationCost.budget A B H
          (fun t => (PrescribedExteriorTransport.sourceDefect ε μ (ClusterVarianceDynamics.exteriorField ε μ u) (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t : ℝ)) Ω t) ≤ C0),
      (∀ t ∈ Icc (0 : ℝ) T, ∀ i,
        0 ≤ variance (μ i t) ∧ 0 ≤ deficit η (μ i t) ∧
        variance (μ i t) + deficit η (μ i t) ≤ C * η ^ 2 ∧
        Integrable (fun x : Plane => μ i t x * ‖x - centers μ i t‖ ^ 24) volume ∧
        0 ≤ (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ∧
        (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ≤ C * (η * (1 + spre + t)) ^ 8 ∧
        (∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) → μ i t x = 0) ∧
        C * SupportScale.polynomialRadius η (spre + t) ≤
          C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) ∧
        C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) < r) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i,
        HasDerivAt (centers μ i) (centroidRate (μ i) u t) t ∧
        ‖deriv (centers μ i) t - PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) (ClusterVarianceDynamics.exteriorField ε μ u) t i‖ ≤
          C * η ^ 2 * (1 + H t)) := by
  obtain ⟨Rs,hRs,hRsr,hRs1,ηs,hηs,hηs1,hηsr,Cs,hCs,hSupport⟩ :=
    GivenExteriorUnstoppedSupportC1.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  obtain ⟨Rm,hRm,hRmr,hRmell,hRm1,ηm,hηm,hηm1,hηmr,Cm,hCm,hGrowth⟩ :=
    GivenExteriorPhysicalGrowthC1.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  let Cv := VarianceConcentration.boundConstant (Fintype.card ι) ell C0 Cinit
  have hCv : 0 ≤ Cv := VarianceConcentration.boundConstant_nonneg (Nat.cast_nonneg _) hell hC0 hCinit
  let J := 256 * (Fintype.card ι : ℝ) / ell ^ 3
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let C := 1 + Cs + Cm + Cv + (J + 1)*Cv
  have hC1 : 1 ≤ C := by dsimp only [C]; nlinarith only [hCs,hCm,hCv,hJ]
  have hCCs : Cs ≤ C := by dsimp only [C]; nlinarith only [hCs,hCm,hCv,hJ]
  have hCCm : Cm ≤ C := by dsimp only [C]; nlinarith only [hCs,hCm,hCv,hJ]
  have hCCv : Cv ≤ C := by dsimp only [C]; nlinarith only [hCs,hCm,hCv,hJ]
  have hCJ : J*Cv ≤ C := by dsimp only [C]; nlinarith only [hCs,hCm,hCv,hJ]
  let Ra := min Rm (r/4)
  have hRa : 0 < Ra := lt_min hRm (by positivity)
  have hRar : Ra < r/2 := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨ηa,hηa,_,hSmall⟩ := SupportScale.exists_threshold hCs.le hRa
  obtain ⟨ηp,hηp,hPowerSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((SupportScale.tendsto_smallPower_zero C).eventually_lt_const hr)
  let η₀ := min ηs (min ηm (min ηa (ηp/2)))
  have hη₀ : 0 < η₀ := lt_min hηs (lt_min hηm (lt_min hηa (half_pos hηp)))
  refine ⟨η₀,hη₀,(min_le_left _ _).trans_lt hηs1,C,hC1,?_⟩
  intro η T hη hηη hT ε μ μ₀ hε hεsum u X Y hflow htransport h1 hTop hpos hheight hmass hc
    hinit spre hpre htime hinit24 hinitSupport hμ hu U Ao Co hU hAo hCo hRange hspeed hmod
    hsep hVC hVSlice hGC hDiv hV hG A B H Ω hΩ hAm hBm hHm
    hA0 hB0 hH0 hsup hDA hDB hDH hBudgetI hBudget
  have hηs' : η < ηs := hηη.trans_le (min_le_left _ _)
  have hηm' : η < ηm := hηη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hηa' : η < ηa := hηη.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hηp' : η < ηp := (hηη.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))).trans (half_lt_self hηp)
  have hη1 : η ≤ 1 := hηs'.le.trans hηs1.le
  have huAE : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
    simpa only [← Measure.prod_restrict,Measure.restrict_univ] using
      hu.aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  have hsep' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i j : ι) (hji : j ≠ i) := hsep t ht i j hji.symm
  have hgraph (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      (t,centers μ i t) ∈ {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧
        p.2 ∈ Metric.ball (centers μ i p.1) (4*r)} :=
    ⟨ht,Metric.mem_ball_self (by positivity)⟩
  have hMean := SourceMeanCenterC0.transported_source_data ε hT hell hflow htransport h1 hc hμ
    huAE hU hspeed hsep' hΩ hVC hgraph
  have hWm := hMean.2.2.2.2.2.2.1
  have hsupport := hSupport hη hηs' hT ε μ μ₀ hε hεsum hflow htransport h1 hTop hpos hheight hmass hc
    hinit hpre htime hinit24 hinitSupport hμ hu hU hAo hCo hRange hspeed hmod hsep
    hVC hVSlice hGC hDiv hV hG A B H (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ))
    hΩ hAm hBm hHm hWm hA0 hB0 hH0 hsup hDA hDB hDH hBudgetI hBudget
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) Ra → μ i t x=0 := by
    have hh := hSmall η hη hηa' (spre+t) (by linarith [ht.1]) (by linarith [ht.2])
    filter_upwards [(hsupport t ht i).2] with x hx
    exact fun hn => hx (fun hin => hn (Metric.closedBall_subset_closedBall hh.le hin))
  have hsMoment (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) Rm → μ i t x=0 := by
    filter_upwards [hs t ht i] with x hx
    exact fun hn => hx (fun hin => hn (Metric.closedBall_subset_closedBall (min_le_left _ _) hin))
  obtain ⟨P,hP,hPs,hDP,hComp,hmatch,hvar,hmom⟩ :=
    hGrowth hη hηm' hT ε μ μ₀ hε hεsum hflow htransport h1 hTop hpos hheight hmass hc
      hinit hpre htime hinit24 hμ huAE hU hspeed hsMoment hsep hVC hVSlice hGC hDiv hV hG
      A B H (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) hΩ hAm hBm hHm hWm
      hA0 hB0 hH0 hsup hDA hDB hDH hBudgetI hBudget
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :=
    IntervalClusterEnergy.transported_patch_properties hT hflow (htransport i)
      (h1 i) (hTop i) (hpos i) (hmass i) ht
  have hI0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) : 0 ≤ variance (μ i t) :=
    integral_nonneg_of_ae ((hp t ht i).2.2.1.mono fun x hx => mul_nonneg hx (sq_nonneg _))
  have hIi (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) : variance (μ i t) ≤ Cv*η^2 :=
    (Finset.single_le_sum (fun j _ => hI0 t ht j) (Finset.mem_univ i)).trans (hvar t ht).2.1
  constructor
  · intro t ht i
    have hID : variance (μ i t)+deficit η (μ i t) ≤ Cv*η^2 :=
      (Finset.single_le_sum (fun j _ => add_nonneg (hI0 t ht j) ((hvar t ht).2.2 j))
        (Finset.mem_univ i)).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hvar t ht).1)
    have hpoly : 0 ≤ SupportScale.polynomialRadius η (spre+t) := by
      unfold SupportScale.polynomialRadius
      exact mul_nonneg (Real.rpow_nonneg hη.le _) (Real.rpow_nonneg (by linarith [ht.1]) _)
    refine ⟨hI0 t ht i,(hvar t ht).2.2 i,
      hID.trans (mul_le_mul_of_nonneg_right hCCv (sq_nonneg η)),(hmom i t ht).1,
      (hmom i t ht).2.1,(hmom i t ht).2.2.trans
        (mul_le_mul_of_nonneg_right hCCm (by positivity)),?_,?_,hPowerSmall ⟨hη,hηp'⟩⟩
    · filter_upwards [(hsupport t ht i).2] with x hx
      exact fun hn => hx (fun hin => hn (Metric.closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right hCCs hpoly) hin))
    · exact (mul_le_mul_of_nonneg_left
        (SupportScale.polynomialRadius_le hη hη1 (by linarith [ht.1]) (by linarith [ht.2]))
        (zero_le_one.trans hC1)).trans_eq (by ring)
  · have hcent (i : ι) := IntervalCentroidTransport.centroid_transport hT hflow (htransport i)
      (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) huAE hU hspeed
    have hεabs (i : ι) : |ε i|=1 := by
      rcases sq_eq_one_iff.mp (hε i) with hi | hi <;> simp only [hi,abs_one,abs_neg]
    have hsBall (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
        ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (centers μ i t) (r/2) → μ i t x=0 := by
      filter_upwards [hs t ht i] with x hx
      exact fun hn => hx (fun hin => hn (Metric.mem_ball.mpr
        ((Metric.mem_closedBall.mp hin).trans_lt hRar)))
    filter_upwards [ae_all_iff.mpr (fun i => (hcent i).2.2.1),
      huAE.prodMk_left.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with t hdt hut htm
    have ht : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self htm
    intro i
    let V := ClusterVarianceDynamics.exteriorField ε μ u
    have hfield (x : Plane) : u t x=canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x+V t x := by
      dsimp only [V,ClusterVarianceDynamics.exteriorField]
      abel
    refine ⟨hdt i,?_⟩
    have hsrc := CentroidDynamics.sourceRate_eq_centroidRate ε μ u V
      (fun j => (hp t ht j).1) (fun j => (hp t ht j).2.1) (fun j => (hp t ht j).2.2.2)
      hut (hspeed t ht) hfield i
    have hInternal := CentroidAveragingError.internal_centroid_error ε (fun j => μ j t) i hεabs
      (fun j => (hp t ht j).1) (fun j => (hp t ht j).2.1) (fun j => (hp t ht j).2.2.1)
      (fun j => (hp t ht j).2.2.2) (half_pos hr) hell (by linarith) (hsBall t ht) (hsep' t ht i)
    have hV2 (x : Plane) (hx : ‖x-centers μ i t‖ < 2*(r/2)) : ContDiffAt ℝ 2 (V t) x := by
      have hxt : x ∈ Metric.ball (centers μ i t) (4*r) := by
        change dist x (centers μ i t)<4*r
        rw [dist_eq_norm]
        linarith
      exact ((hVSlice i t ht).contDiffAt (Metric.isOpen_ball.mem_nhds hxt)).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hExterior := CentroidAveragingError.exterior_centroid_error (V := V t) (half_pos hr)
      (hp t ht i).2.1 (hp t ht i).2.2.1 (hp t ht i).2.2.2 (hsBall t ht i) hV2
      (fun x hx => hDH t ht i x (by
        change ‖x-centers μ i t‖<2*(r/2) at hx
        linarith only [hx,hr]))
    have hInternalEq : (∫ x : Plane, μ i t x • CentroidAveragingError.internalField ε (fun j => μ j t) i x)-
        CentroidAveragingError.pointField ε (fun j => μ j t) i=CentroidDynamics.internalError ε μ i t := by
      rw [hInternal.2.1]
      simp only [CentroidDynamics.internalError,ClusterImpulse.internalError,CentroidAveragingError.pointField,
        smul_sub,Finset.sum_sub_distrib]
    have hδint : ‖CentroidDynamics.internalError ε μ i t‖ ≤ J*(∑ j,variance (μ j t)) := by
      rw [←hInternalEq]
      exact hInternal.2.2.2
    have hδext : ‖CentroidDynamics.exteriorError (μ i) V t‖ ≤ H t*variance (μ i t) := hExterior.2
    have heq : deriv (centers μ i) t-PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) V t i=
        CentroidDynamics.internalError ε μ i t+CentroidDynamics.exteriorError (μ i) V t := by
      change deriv (centroid (μ i)) t-_=_
      rw [(hdt i).deriv,←hsrc.2.2.2]
      change CentroidDynamics.pointVelocity ε μ V i t+CentroidDynamics.internalError ε μ i t+
        CentroidDynamics.exteriorError (μ i) V t-CentroidDynamics.pointVelocity ε μ V i t=_
      abel
    rw [heq]
    calc
      _ ≤ J*(∑ j,variance (μ j t))+H t*variance (μ i t) :=
        (norm_add_le _ _).trans (add_le_add hδint hδext)
      _ ≤ J*(Cv*η^2)+H t*(Cv*η^2) :=
        add_le_add (mul_le_mul_of_nonneg_left (hvar t ht).2.1 hJ)
          (mul_le_mul_of_nonneg_left (hIi t ht i) (hH0 t ht))
      _ ≤ C*η^2*(1+H t) := by
        have h1 := mul_le_mul_of_nonneg_right hCJ (sq_nonneg η)
        have h2 := mul_le_mul_of_nonneg_right hCCv (mul_nonneg (sq_nonneg η) (hH0 t ht))
        nlinarith only [h1,h2]

end EulerLean.Patch.GivenExteriorFullConcentrationC1
