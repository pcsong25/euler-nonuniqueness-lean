import EulerLean.Patch.ClusterSourceEnergyRateC1
import EulerLean.Patch.IntervalSignedVarianceTransport
import EulerLean.Patch.RigidSourceRateProductC1
import EulerLean.Foundation.InteriorIntervalAE
import EulerLean.Foundation.MovingBallInteriorCylinder

/-!
# Original rigid corrected energy with only interior field C1

Source: (7.3)--(7.4), PDF pp.76--77. The SAME original neutral transported
family gives original corrected-energy closed continuity and genuine
compact-interior AC. Actual centroid jets and their closed continuity
construct fixed receiving cylinders before the radial source identity.
The actual signed variance law and an AC Omega then give the true rigid
product derivative on ONE common conull interior time set.

No global rigid-rate integrability, closed rigid-energy AC/FTC, variance
bound, prescribed-potential time jet or endpoint field jet is assumed or
asserted. The frame vectors are arbitrary; global budgets are separate.
-/

noncomputable section
namespace EulerLean.Patch.MatchingRigidEnergyLocalC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open scoped ENNReal Topology

theorem energy_transport_local {ι : Type*} [Fintype ι] [LinearOrder ι]
    {T : ℝ} (hT : 0 < T) (η : ℝ) (ε : ι → ℝ)
    (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hεsum : ∑ i, ε i = 0)
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
    {R r ell : ℝ} (hr : 0 < r) (hRr : R < r) (hell : 0 < ell)
    (hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ell ≤ ‖centers μ i t - centers μ j t‖)
    {P : ℝ × Plane → ℝ} (hP : Continuous P)
    (hPSlice : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t, x)))
    (hV : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
      {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)})
    (hSlice : ∀ i t, t ∈ Ioo (0 : ℝ) T → ContDiffOn ℝ (⊤ : ℕ∞)
      (ClusterVarianceDynamics.exteriorField ε μ u t) (Metric.ball (centers μ i t) (3*r)))
    (hdiv : ∀ i t, t ∈ Ioo (0 : ℝ) T → ∀ x ∈ Metric.ball (centers μ i t) (3*r),
      LinearMap.trace ℝ Plane (fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u t) x).toLinearMap = 0)
    (hmatch : ∀ i t, t ∈ Ioo (0 : ℝ) T → ∀ x ∈ Metric.ball (centers μ i t) (3*r),
      perp (gradient (fun z => P (t,z)) x) = ClusterVarianceDynamics.exteriorField ε μ u t x)
    (c a : ℝ → Plane) {Ω : ℝ → ℝ} (hΩ : AbsolutelyContinuousOnInterval Ω 0 T) :
    (∀ i, AbsolutelyContinuousOnInterval (centers μ i) 0 T) ∧
      ContinuousOn (RigidClusterEnergyTransport.energy η ε μ P Ω) (Icc (0 : ℝ) T) ∧
      (∀ a ∈ Ioo (0 : ℝ) T, ∀ b ∈ Ioo (0 : ℝ) T, a ≤ b →
        AbsolutelyContinuousOnInterval (RigidClusterEnergyTransport.energy η ε μ P Ω) a b) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (RigidClusterEnergyTransport.energy η ε μ P Ω)
          (RigidEnergyRateEstimateC1.radialSourceRate ε μ u P c a Ω t) t) ∧
      AbsolutelyContinuousOnInterval (fun t => ∑ i, CorrectedEnergyStatic.variance (μ i t)) 0 T ∧
      ContinuousOn (fun t => ∑ i, CorrectedEnergyStatic.variance (μ i t)) (Icc (0 : ℝ) T) := by
  let b := centers μ
  have hSmall (i : ι) :
      {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (b i p.1) r} ⊆
        {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (b i p.1) (3*r)} :=
    fun _ hp => ⟨hp.1, Metric.ball_subset_ball (by linarith) hp.2⟩
  have hQ := IntervalMatchingCenteredPotentialEnergyLocal.energy_transport_local hT η ε μ μ₀
    hflow htransport h1 hTop hmass hc hεsum hμ hu hU hspeed hr hRr hell hs hsep hP hPSlice
    (fun i => (hV i).mono (hSmall i))
    (fun i t ht => (hSlice i t ht).mono (Metric.ball_subset_ball (by linarith)))
    (fun i t ht x hx => hdiv i t ht x (Metric.ball_subset_ball (by linarith) hx))
    (fun i p ht hx => hmatch i p.1 ht p.2 (Metric.ball_subset_ball (by linarith) hx))
  have hVar := IntervalSignedVarianceTransport.signed_variance_transport hT ε μ μ₀
    hflow htransport h1 hTop hmass hc hμ hu hU hspeed
  have hΩhalf : AbsolutelyContinuousOnInterval (fun t => Ω t / 2) 0 T := by
    simpa only [div_eq_mul_inv, mul_comm] using hΩ.const_mul (2 : ℝ)⁻¹
  have hProduct := hΩhalf.fun_mul hVar.2.1
  have hClosed : ContinuousOn (RigidClusterEnergyTransport.energy η ε μ P Ω) (Icc (0 : ℝ) T) :=
    hQ.2.2.1.add (hProduct.continuousOn.mono Icc_subset_uIcc)
  have hLocal : ∀ a ∈ Ioo (0 : ℝ) T, ∀ d ∈ Ioo (0 : ℝ) T, a ≤ d →
      AbsolutelyContinuousOnInterval (RigidClusterEnergyTransport.energy η ε μ P Ω) a d := by
    intro a ha d hd had
    have hSub : uIcc a d ⊆ uIcc (0 : ℝ) T := by
      simpa only [uIcc_of_le had, uIcc_of_le hT.le] using Icc_subset_Icc ha.1.le hd.2.le
    exact ((hQ.2.2.2 a ha d hd had).2.1).add (hProduct.mono hSub)
  have hQD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt (energy η ε μ P) (IntervalMatchingCenteredPotentialEnergyLocal.naturalRate ε μ u P t) t :=
    InteriorIntervalAE.of_compact_interior (fun a ha d hd had => (hQ.2.2.2 a ha d hd had.le).2.2)
  have hCent (i : ι) := IntervalCentroidTransport.centroid_transport hT hflow (htransport i)
    (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) hu hU hspeed
  have hbC (i : ι) : ContinuousOn (b i) (Icc (0 : ℝ) T) :=
    (hCent i).2.1.continuousOn.mono Icc_subset_uIcc
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      MemLp (μ i t) 1 volume ∧ MemLp (μ i t) ⊤ volume ∧ (∫ x : Plane, μ i t x) = 1 := by
    obtain ⟨_, _, hprops⟩ := IntervalLogTransport.memLp_support_mass hT hflow (htransport i)
      (h1 i) (hTop i) (hc i) hU hspeed
    exact ⟨(hprops t ht).1, (hprops t ht).2.1, (hprops t ht).2.2.2.trans (hmass i)⟩
  obtain ⟨Rc, _, hCoarse⟩ := IntervalClusterEnergy.exists_common_support hT hflow htransport hc hU hspeed
  have hRadial : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      IntervalMatchingCenteredPotentialEnergyLocal.naturalRate ε μ u P t =
        ClusterSourceEnergyRateC1.radialSourceRate ε μ u P t := by
    filter_upwards [ae_all_iff.mpr (fun i => (hCent i).2.2.1),
      hu.prodMk_left.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with t hbt hut ht
    have hCylinder (i : ι) := MovingBallInteriorCylinder.exists_two_three (hbC i) ht hr
    choose I hI htI hIS hIT using hCylinder
    have hVC (i : ι) : ContDiffOn ℝ 1
        (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (I i ×ˢ Metric.ball (b i t) (2*r)) := (hV i).mono (hIT i)
    have hSC (i : ι) (s : ℝ) (hsI : s ∈ I i) :
        ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u s)
          (Metric.ball (b i t) (2*r)) :=
      (hSlice i s (hIS i hsI)).mono (fun x hx =>
        (hIT i (show (s,x) ∈ I i ×ˢ Metric.ball (b i t) (2*r) from ⟨hsI,hx⟩)).2)
    have hDC (i : ι) (s : ℝ) (hsI : s ∈ I i) (x : Plane) (hx : x ∈ Metric.ball (b i t) (2*r)) :
        LinearMap.trace ℝ Plane (fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u s) x).toLinearMap = 0 :=
      hdiv i s (hIS i hsI) x (hIT i (show (s,x) ∈ I i ×ˢ Metric.ball (b i t) (2*r) from ⟨hsI,hx⟩)).2
    have hMC (i : ι) (s : ℝ) (hsI : s ∈ I i) (x : Plane) (hx : x ∈ Metric.ball (b i t) (2*r)) :
        perp (gradient (fun z => P (s,z)) x) = ClusterVarianceDynamics.exteriorField ε μ u s x :=
      hmatch i s (hIS i hsI) x (hIT i (show (s,x) ∈ I i ×ˢ Metric.ball (b i t) (2*r) from ⟨hsI,hx⟩)).2
    apply ClusterSourceEnergyRateC1.naturalRate_eq_radial ε μ u P t
      (fun i => (hp t (Ioo_subset_Icc_self ht) i).1)
      (fun i => (hp t (Ioo_subset_Icc_self ht) i).2.1)
      (fun i => (hp t (Ioo_subset_Icc_self ht) i).2.2) hut (hspeed t (Ioo_subset_Icc_self ht)) hr
      (fun i => (hs t (Ioo_subset_Icc_self ht) i).mono fun x hx hn =>
        hx (fun hin => hn (Metric.closedBall_subset_closedBall hRr.le hin))) hbt I hI htI
      hVC hSC hDC
      (fun i s _ => (hPSlice s).differentiable (by simp) |>.differentiableOn)
      hMC
  have hΩD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt Ω (deriv Ω t) t := by
    filter_upwards [hΩ.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with t ht htm
    exact (ht (by simpa only [uIcc_of_le hT.le] using Ioo_subset_Icc_self htm)).hasDerivAt
  have hRigidD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt (RigidClusterEnergyTransport.energy η ε μ P Ω)
        (RigidEnergyRateEstimateC1.radialSourceRate ε μ u P c a Ω t) t := by
    filter_upwards [hQD, hVar.2.2.1, hΩD, hRadial, ae_restrict_mem measurableSet_Ioo]
      with t hQt hSVt hΩt hRate ht
    rw [RigidSourceRateProductC1.sourceRate_eq_productRate ε μ u P c a Ω t
      (fun i => (hp t (Ioo_subset_Icc_self ht) i).1)
      (fun i => (hp t (Ioo_subset_Icc_self ht) i).2.1) (hCoarse t (Ioo_subset_Icc_self ht))]
    have hd := hQt.add ((hΩt.div_const 2).mul hSVt)
    rw [hRate] at hd
    convert! hd using 1
    ring
  exact ⟨hQ.1, hClosed, hLocal, hRigidD, hVar.2.2.2.2.1, hVar.2.2.2.2.2⟩

end EulerLean.Patch.MatchingRigidEnergyLocalC1
