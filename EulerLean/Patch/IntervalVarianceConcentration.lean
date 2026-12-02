import EulerLean.Patch.VarianceConcentration
import EulerLean.Patch.IntervalClusterEnergy

/-!
# Actual concentration on arbitrary nonnegative physical intervals

The source interval is [0,T], with no upper bound on T. All genuine
original-time centroid, variance and energy laws discharge the scalar
closure hypotheses. The bound constant is the SAME normalized constant,
fixed before eta and T, using only the integrated source budget.
The zero-time case follows from actual initial transport and singleton FTC.
No normalized unit-canonical decomposition is asserted. High moment and
sharp support control remain separate obligations.
-/

noncomputable section
namespace EulerLean.Patch.IntervalVarianceConcentration

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open VarianceConcentration
open scoped ENNReal Topology

theorem interval_bound {ι : Type*} [Fintype ι] [LinearOrder ι]
    {T : ℝ} (hT : 0 ≤ T)
    {η r ell C0 Cinit : ℝ} (hη : 0 < η) (hηr : η < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hεsum : ∑ i, ε i = 0)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hinit : ∀ i, variance (μ₀ i) + deficit η (μ₀ i) ≤ Cinit * η ^ 2)
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i)) (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u) (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centers μ i t) r → μ i t x = 0)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ell ≤ ‖centers μ i t - centers μ j t‖)
    {P : ℝ × Plane → ℝ} {K S : Set (ℝ × Plane)}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hP : ContDiffOn ℝ 3 P S)
    (hTube : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane),
      μ i t x ≠ 0 → (t, x) ∈ K)
    (hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, (t, centers μ i t) ∈ K)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) S)
    (hdiv : ∀ p ∈ S, LinearMap.trace ℝ Plane
      (MaterialStreamHessian.spatialJacobian
        (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) p).toLinearMap = 0)
    (hstream : ∀ p ∈ S, perp (gradient (fun y : Plane => P (p.1, y)) p.2) =
      ClusterVarianceDynamics.exteriorField ε μ u p.1 p.2)
    (J : ℝ → ι → Set ℝ) (hJ : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, IsOpen (J t i))
    (htJ : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, t ∈ J t i)
    (hJS : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, J t i ×ˢ Metric.ball (centers μ i t) (2 * r) ⊆ S)
    (A B H : ℝ → ℝ) (c a : ℝ → Plane) {Ω : ℝ → ℝ}
    (hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (hA : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T))) (hB : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hH : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hW : AEStronglyMeasurable (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) (hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (hH0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ H t)
    (hsup : ∀ t ∈ Icc (0 : ℝ) T, A t + |Ω t| ≤ C0)
    (hDA : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.ball (centers μ i t) (2 * r) →
      ‖fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u t) x‖ ≤ A t)
    (hDB : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centers μ i t‖ < 2 * r →
      ‖MaterialStreamHessian.materialJacobian
        (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (PointEnergyVelocity.pointVelocity ε (centers μ) P t i) (t, x)‖ ≤ B t)
    (hbudgeti : Integrable (RotationCost.budget A B H
      (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) Ω) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hbudget : (∫ t in 0..T, RotationCost.budget A B H
      (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) Ω t) ≤ C0)
    (he1 : 4 * r ^ 2 / Real.log (r / η) ≤ 1)
    (hsmall : 2 * stabilityConstant (Fintype.card ι) ell C0 *
      (4 * r ^ 2 / Real.log (r / η)) ≤ 1 / 2) :
    ∀ t ∈ Icc (0 : ℝ) T,
      (∑ i, (variance (μ i t) + deficit η (μ i t))) +
        |RigidClusterEnergyTransport.energy η ε μ P Ω t| ≤
          boundConstant (Fintype.card ι) ell C0 Cinit * η ^ 2 := by
  let m : ℝ := Fintype.card ι
  let C := stabilityConstant m ell C0
  let G := rateConstant m ell
  let Kb := (1 + C0) * C0
  let N := (C + 1 / 2) * m * Cinit
  let I (t : ℝ) := ∑ i, variance (μ i t)
  let D (t : ℝ) := ∑ i, deficit η (μ i t)
  let Q := RigidClusterEnergyTransport.energy η ε μ P Ω
  let q := RigidClusterEnergyTransport.sourceRate ε μ u P c a Ω
  let W (t : ℝ) : ℝ := RigidEnergyRateEstimate.defectBound ε μ P c a Ω t
  let k := RotationCost.cost A B W Ω
  let e := 4 * r ^ 2 / Real.log (r / η)
  have hr : 0 < r := hη.trans hηr
  have hrl8 : r ≤ ell / 8 := hrl.trans (by linarith)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hC : 0 ≤ C := by dsimp [C, stabilityConstant]; positivity
  have hG : 0 ≤ G := by dsimp [G, rateConstant]; positivity
  have hKb : 0 ≤ Kb := mul_nonneg (by linarith) hC0
  have hN : 0 ≤ N := mul_nonneg (mul_nonneg (by linarith) hm) hCinit
  have he0 : 0 ≤ e := div_nonneg (by positivity)
    (Real.log_pos ((one_lt_div hη).mpr hηr)).le
  have hzero (i : ι) : μ i 0 =ᵐ[volume] μ₀ i := by
    filter_upwards [hflow.trajectories, htransport i 0 ⟨le_rfl, hT⟩] with x hx hh
    rwa [hx.2.1] at hh
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      MemLp (μ i t) 1 volume ∧ MemLp (μ i t) ⊤ volume ∧
        (∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i t x) ∧ (∫ x : Plane, μ i t x) = 1 := by
    by_cases hTp : 0 < T
    · exact IntervalClusterEnergy.transported_patch_properties hTp hflow (htransport i)
        (h1 i) (hTop i) (hpos i) (hmass i) ht
    · have ht0 : t = 0 := by linarith [ht.1, ht.2]
      subst t
      refine ⟨(memLp_congr_ae (hzero i)).mpr (h1 i),
        (memLp_congr_ae (hzero i)).mpr (hTop i), ?_, (integral_congr_ae (hzero i)).trans (hmass i)⟩
      filter_upwards [hzero i, hpos i] with x hx hh
      rwa [hx]
  have hheight' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      ∀ᵐ x ∂(volume : Measure Plane), μ i t x ≤ (Real.pi * η ^ 2)⁻¹ := by
    have heq := ((hflow.inverse_at t ht).transport_iff (μ i t) (μ₀ i)).mp (htransport i t ht)
    filter_upwards [heq, (hflow.inverse_at t ht).inverse_measurePreserving.quasiMeasurePreserving.ae
      (hheight i)] with x hx hh
    rw [hx]
    exact hh
  have hI0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ I t :=
    Finset.sum_nonneg fun i _ => integral_nonneg_of_ae
      ((hp t ht i).2.2.1.mono fun x hx => mul_nonneg hx (sq_nonneg _))
  have hD0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ D t :=
    Finset.sum_nonneg fun i _ => BallRearrangement.deficit_nonneg hη (hp t ht i).1
      (hp t ht i).2.2.1 (hheight' t ht i) (hp t ht i).2.2.2
      (LogarithmicTaylor.ae_support_origin (hs t ht i))
  have hΩb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : |Ω t| ≤ C0 := by linarith [hsup t ht, hA0 t ht]
  have hAb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : A t ≤ C0 := by linarith [hsup t ht, abs_nonneg (Ω t)]
  have hPprod (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) (s : ℝ) (hsJ : s ∈ J t i)
      (x : Plane) (hx : x ∈ Metric.ball (centers μ i t) (2 * r)) : ContDiffAt ℝ 3 P (s, x) :=
    hP.contDiffAt (hS.mem_nhds (hJS t ht i ⟨hsJ, hx⟩))
  have hVprod (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) := (hV.mono (hJS t ht i))
  have hdivprod (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) (s : ℝ) (hsJ : s ∈ J t i)
      (x : Plane) (hx : x ∈ Metric.ball (centers μ i t) (2 * r)) := hdiv (s, x) (hJS t ht i ⟨hsJ, hx⟩)
  have hstreamprod (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) (s : ℝ) (hsJ : s ∈ J t i)
      (x : Plane) (hx : x ∈ Metric.ball (centers μ i t) (2 * r)) := hstream (s, x) (hJS t ht i ⟨hsJ, hx⟩)
  have hP2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) (x : Plane)
      (hx : ‖x - centers μ i t‖ < 2 * r) : ContDiffAt ℝ 2 (fun y : Plane => P (t, y)) x :=
    ((hPprod t ht i t (htJ t ht i) x (by simpa only [Metric.mem_ball, dist_eq_norm] using hx)).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by norm_num)
  have hHess (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) (x : Plane)
      (hx : ‖x - centers μ i t‖ < 2 * r) :
      ‖AdaptedDerivativeBounds.secondDerivative (fun y : Plane => P (t, y)) x‖ ≤ C0 := by
    have hxb : x ∈ Metric.ball (centers μ i t) (2 * r) := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hx
    have hslice : ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u t)
        (Metric.ball (centers μ i t) (2 * r)) :=
      (hVprod t ht i).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨htJ t ht i, hy⟩)
    rw [norm_secondDerivative_slice_of_stream Metric.isOpen_ball (hstreamprod t ht i t (htJ t ht i))
      hxb ((hslice.contDiffAt (Metric.isOpen_ball.mem_nhds hxb)).differentiableAt (by simp))]
    exact (hDA t ht i x hxb).trans (hAb t ht)
  have hstatic (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : |Q t + D t / 2| ≤ C * I t := by
    have hb := CorrectedEnergyAbsorption.rigidEnergy_bound η ε (fun i => μ i t) (fun x => P (t, x))
      (Ω t) hε (fun i => (hp t ht i).1) (fun i => (hp t ht i).2.1)
      (fun i => (hp t ht i).2.2.1) (fun i => (hp t ht i).2.2.2) hεsum hr hell hrl8
      (hs t ht) (hsep t ht) (hP2 t ht) (hHess t ht)
    have hc : 16 * m / ell ^ 2 + C0 + |Ω t| / 2 ≤ C := by
      dsimp only [C, stabilityConstant]
      linarith [hΩb t ht]
    have hb' : |Q t + D t / 2| ≤ (16 * m / ell ^ 2 + C0 + |Ω t| / 2) * I t := by
      simpa only [Q, D, I, m, RigidClusterEnergyTransport.energy, RigidClusterEnergyTransport.signedVariance,
      ClusterCorrectedTransport.energy, CorrectedEnergyAbsorption.rigidEnergy, one_div,
        div_eq_mul_inv, mul_comm, one_mul] using hb
    exact hb'.trans (mul_le_mul_of_nonneg_right hc (hI0 t ht))
  have hvariance (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : I t ≤ 2 * m * η ^ 2 + e * D t := by
    have hv := VarianceDeficit.sum_variance_le_source hη hηr (fun i => μ i t)
      (fun i => (hp t ht i).1) (fun i => (hp t ht i).2.2.1) (hheight' t ht)
      (fun i => (hp t ht i).2.2.2) (hs t ht)
    simpa only [I, D, e, m, mul_assoc, mul_comm, mul_left_comm] using hv
  have htotalStream : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane), total ε μ t x ≠ 0 →
      perp (gradient (fun y : Plane => P (t, y)) x) = LogEnergyCancellation.exteriorField (total ε μ) u t x := by
    intro t ht
    filter_upwards [IntervalClusterEnergy.support_tube_total ε hTube t ht] with x hx
    exact fun hn => hstream (t, x) (hKS (hx hn))
  have hcenterStream (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :=
    hstream (t, centers μ i t) (hKS (hCenters t ht i))
  have hQlaw : AbsolutelyContinuousOnInterval Q 0 T ∧
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt Q (q t) t := by
    by_cases hTp : 0 < T
    · have hQtAll := IntervalClusterEnergy.energy_transport_local hTp η ε μ μ₀ hflow htransport
        h1 hTop hpos hmass hc hεsum hμ hu hU hspeed hK hS hKS (hP.of_le (by norm_num))
        hTube hCenters htotalStream hcenterStream hell hsep c a hΩ
      exact ⟨hQtAll.2.2.2.1, hQtAll.2.2.2.2.1⟩
    · have hzT : T = 0 := le_antisymm (le_of_not_gt hTp) hT
      subst T
      have hi : Integrable q ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 0)) := by simp
      apply IntervalScalarTransport.regularity_of_integral_equation (m₀ := Q 0) (le_refl (0 : ℝ)) hi
      intro t ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst t
      simp
  have hAE_A : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ A t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hA0 t ht
  have hAE_B : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ B t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hB0 t ht
  have hcost := RotationCost.cost_integrable_and_integral_bound hT hΩ hC0 hA hB hH hW
    hAE_A hAE_B hH0 (Eventually.of_forall fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t).coe_nonneg)
    hbudgeti hΩb hbudget
  have hu' := hu
  have hεabs (i : ι) : |ε i| = 1 := by
    have hh : |ε i| ^ 2 = 1 := by simpa only [sq_abs] using hε i
    nlinarith [abs_nonneg (ε i)]
  have hrate : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), |q t| ≤ G * k t * I t := by
    filter_upwards [hu'.prodMk_left.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with t hut htmem
    have ht := Ioo_subset_Icc_self htmem
    exact RigidEnergyRateEstimate.source_rate_bound_at ε μ u P c a Ω t hεabs
      (fun i => (hp t ht i).1) (fun i => (hp t ht i).2.1) (fun i => (hp t ht i).2.2.1)
      (fun i => (hp t ht i).2.2.2) hut (hspeed t ht) hr hell hrl8 (hA0 t ht) (hB0 t ht)
      (hs t ht) (hsep t ht) (J t) (hJ t ht) (htJ t ht) (hVprod t ht) (hdivprod t ht)
      (hPprod t ht) (hstreamprod t ht) (fun i x hx => hDA t ht i x
        (Metric.ball_subset_ball (by linarith : r ≤ 2 * r) hx)) (hDB t ht)
  have hinit' (i : ι) : variance (μ i 0) + deficit η (μ i 0) ≤ Cinit * η ^ 2 := by
    rw [(variance_deficit_congr (hzero i) η).1, (variance_deficit_congr (hzero i) η).2]
    exact hinit i
  have hQ0 : |Q 0| ≤ N * η ^ 2 := by
    have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
    have hi := InitialClusterEnergy.general_initial_energy_bound hη ε (fun i => μ i 0)
      (fun x => P (0, x)) (Ω 0) Cinit hε (fun i => (hp 0 ht0 i).1)
      (fun i => (hp 0 ht0 i).2.1) (fun i => (hp 0 ht0 i).2.2.1) (hheight' 0 ht0)
      (fun i => (hp 0 ht0 i).2.2.2) hεsum hr hell hrl8 (hs 0 ht0) (hsep 0 ht0)
      (hP2 0 ht0) (hHess 0 ht0) hinit'
    have hcmax : max 0 (16 * m / ell ^ 2 + C0 + |Ω 0| / 2) ≤ C := by
      apply max_le hC
      dsimp only [C, stabilityConstant]
      linarith [hΩb 0 ht0]
    have hcoef := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add_right hcmax (1 / 2)) hm) hCinit)
      (sq_nonneg η)
    exact hi.trans (by simpa only [N, add_comm] using hcoef)
  have hclosed := VarianceDeficitClosure.closure hT hQlaw.1 hQlaw.2 hcost.1 hcost.2.1
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hm) hC hG hKb hN he0 he1 hsmall hI0 hD0
    hvariance hstatic hrate hQ0 (hcost.2.2 T ⟨hT, le_rfl⟩).2
  intro t ht
  have hh := (hclosed.2 t ht).2.2.2.2
  rw [Finset.sum_add_distrib]
  convert! hh using 1
  dsimp only [I, D, Q, C, G, Kb, N, m, boundConstant]
  ring

end EulerLean.Patch.IntervalVarianceConcentration
