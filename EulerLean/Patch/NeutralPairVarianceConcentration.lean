import EulerLean.Patch.NeutralPairEnergyTransport
import EulerLean.Patch.VarianceConcentrationThreshold

/-!
# Actual stopped neutral-pair variance and deficit concentration

Source: Section7.2, PDF pp.80--81. One radius, small integrated-budget
threshold, core threshold and constant precede all transported data and
the original physical interval. The literal pair energy's actual AC/FTC
law and exact cancellation remove the large common mutual translation.
Its rate uses only A+B, with the cross-center quotient explicitly bounded
by A. Genuine rearrangement and the logarithmic deficit tail supply the
variance absorption; no energy, variance or concentration law is input.

This is the stopped variance/deficit core for a genuinely supplied local
stream. Separation and stopped support remain hypotheses. Full Lemma3.3,
including their bootstrap and high-moment/support conclusions, is separate.
-/

noncomputable section
namespace EulerLean.Patch.NeutralPairVarianceConcentration

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open NeutralPairCentroidDynamics NeutralPairEnergyTransport
open scoped ENNReal Topology

def budget (A B H : ℝ → ℝ) (t : ℝ) : ℝ := A t + B t + H t + (H t) ^ 2

def boundConstant (ell A₀ Cinit : ℝ) : ℝ :=
  let C := VarianceConcentration.stabilityConstant 2 ell A₀
  let G := 1 + 128 / ell ^ 2
  let N := (C + 1 / 2) * 2 * Cinit
  let M := (N + 8 * G) * Real.exp (4 * G)
  1 + (1 + 2 * C) * (8 + 4 * M) + 3 * M

theorem exists_constants {r ell A₀ Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hA₀ : 0 ≤ A₀) (hCinit : 0 ≤ Cinit) :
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
    (P : ℝ × Plane → ℝ) {K S : Set (ℝ × Plane)}
    (_hK : IsCompact K) (_hS : IsOpen S) (_hKS : K ⊆ S) (_hP : ContDiffOn ℝ 3 P S)
    (_hTube : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane),
      μ i t x ≠ 0 → (t, x) ∈ K)
    (_hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, (t, centers μ i t) ∈ K)
    (_hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (exterior μ u)) S)
    (_hdiv : ∀ p ∈ S, LinearMap.trace ℝ Plane
      (MaterialStreamHessian.spatialJacobian (Function.uncurry (exterior μ u)) p).toLinearMap = 0)
    (_hstream : ∀ p ∈ S, perp (gradient (fun y : Plane => P (p.1, y)) p.2) = exterior μ u p.1 p.2)
    (J : ℝ → Set ℝ) (_hJ : ∀ t ∈ Icc (0 : ℝ) T, IsOpen (J t))
    (_htJ : ∀ t ∈ Icc (0 : ℝ) T, t ∈ J t)
    (_hJS : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, J t ×ˢ Metric.ball (centroid (μ i) t) (2 * R) ⊆ S)
    (A B H : ℝ → ℝ)
    (_hA : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hB : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t)
    (_hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (_hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (_hsup : ∀ t ∈ Icc (0 : ℝ) T, A t ≤ A₀)
    (_hDA : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centroid (μ i) t‖ < 2 * R →
      ‖fderiv ℝ (exterior μ u t) x‖ ≤ A t)
    (_hDB : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j x, ‖x - centroid (μ j) t‖ < 2 * R →
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry (exterior μ u))
        (pointVelocity μ u t i) (t, x)‖ ≤ B t)
    (_hcross : ∀ t ∈ Icc (0 : ℝ) T,
      ‖exterior μ u t (centroid (μ 0) t) - exterior μ u t (centroid (μ 1) t)‖ ≤ A t * ‖separation μ t‖)
    (_hbudgeti : Integrable (budget A B H) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hbudget : (∫ t in 0..T, budget A B H t) ≤ δ),
      IntervalClusterEnergy.EnergyLaw T (NeutralPairEnergyTransport.energy η μ P) (rate μ u P) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        (∑ i, (variance (μ i t) + deficit η (μ i t))) +
          |NeutralPairEnergyTransport.energy η μ P t| ≤ C * η ^ 2 ∧
        ∀ i, 0 ≤ variance (μ i t) ∧ 0 ≤ deficit η (μ i t) := by
  let R := min (r / 2) (ell / 32)
  have hR : 0 < R := lt_min (half_pos hr) (by positivity)
  have hRr : R < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hRell : R ≤ ell / 16 := (min_le_right _ _).trans (by linarith)
  let C := VarianceConcentration.stabilityConstant 2 ell A₀
  let G : ℝ := 1 + 128 / ell ^ 2
  let N := (C + 1 / 2) * 2 * Cinit
  let δ : ℝ := (1 + G)⁻¹
  have hC : 0 ≤ C := by dsimp [C, VarianceConcentration.stabilityConstant]; positivity
  have hG : 0 < G := by dsimp only [G]; positivity
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hδ : 0 < δ := inv_pos.mpr (by linarith only [hG])
  have hδ1 : δ ≤ 1 := (inv_le_one₀ (by linarith only [hG])).mpr (by linarith only [hG])
  obtain ⟨η₀, hη₀, hη01, hη0R, hsmall⟩ :=
    VarianceConcentrationThreshold.exists_threshold hR 2 ell A₀
  have hCb : 0 < boundConstant ell A₀ Cinit := by
    dsimp only [boundConstant]
    positivity
  refine ⟨R, hR, hRr, hRell, δ, hδ, hδ1, η₀, hη₀, hη01, hη0R,
    boundConstant ell A₀ Cinit, hCb, ?_⟩
  intro η T hη hηη hT μ μ₀ u X Y hflow htransport h1 hTop hpos hheight hmass hc hinit
    hμ hu U hU hspeed hs hsep P K S hK hS hKS hP hTube hCenters hV hdiv hstream
    J hJ htJ hJS A B H hA hB hA0 hB0 hH0 hsup hDA hDB hcross hbudgeti hbudget
  let I (t : ℝ) := ∑ i, variance (μ i t)
  let D (t : ℝ) := ∑ i, deficit η (μ i t)
  let Q := NeutralPairEnergyTransport.energy η μ P
  let q := rate μ u P
  let k (t : ℝ) := A t + B t
  let e := 4 * R ^ 2 / Real.log (R / η)
  have hηR : η < R := hηη.trans hη0R
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) :=
    IntervalClusterEnergy.transported_patch_properties hT hflow (htransport i)
      (h1 i) (hTop i) (hpos i) (hmass i) ht
  have hh (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) :
      ∀ᵐ x ∂(volume : Measure Plane), μ i t x ≤ (Real.pi * η ^ 2)⁻¹ := by
    have heq := ((hflow.inverse_at t ht).transport_iff (μ i t) (μ₀ i)).mp (htransport i t ht)
    filter_upwards [heq, (hflow.inverse_at t ht).inverse_measurePreserving.quasiMeasurePreserving.ae
      (hheight i)] with x hx hy
    rwa [hx]
  have hIp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) : 0 ≤ variance (μ i t) :=
    integral_nonneg_of_ae ((hp t ht i).2.2.1.mono fun x hx => mul_nonneg hx (sq_nonneg _))
  have hDp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) : 0 ≤ deficit η (μ i t) :=
    BallRearrangement.deficit_nonneg hη (hp t ht i).1 (hp t ht i).2.2.1 (hh t ht i)
      (hp t ht i).2.2.2 (LogarithmicTaylor.ae_support_origin (hs t ht i))
  have hI0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ I t := Finset.sum_nonneg fun i _ => hIp t ht i
  have hD0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ D t := Finset.sum_nonneg fun i _ => hDp t ht i
  have hPprod (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) (s : ℝ) (hsJ : s ∈ J t)
      (x : Plane) (hx : x ∈ Metric.ball (centroid (μ i) t) (2 * R)) : ContDiffAt ℝ 3 P (s, x) :=
    hP.contDiffAt (hS.mem_nhds (hJS t ht i ⟨hsJ, hx⟩))
  have hstreamProd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) (s : ℝ) (hsJ : s ∈ J t)
      (x : Plane) (hx : x ∈ Metric.ball (centroid (μ i) t) (2 * R)) :=
    hstream (s, x) (hJS t ht i ⟨hsJ, hx⟩)
  have hVslice (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (exterior μ u t) (Metric.ball (centroid (μ i) t) (2 * R)) :=
    (hV.mono (hJS t ht i)).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htJ t ht, hx⟩)
  have hstatic (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : |Q t + D t / 2| ≤ C * I t := by
    have hv (i : Fin 2) (x : Plane) (hx : ‖x - centroid (μ i) t‖ < 2 * R) :=
      (hVslice t ht i).contDiffAt (Metric.isOpen_ball.mem_nhds
        (by simpa only [Metric.mem_ball, dist_eq_norm] using hx))
    have hb := static_comparison η hR hell (hRell.trans (by linarith)) (hsep t ht)
      (fun i => (hp t ht i).1) (fun i => (hp t ht i).2.1) (fun i => (hp t ht i).2.2.1)
      (fun i => (hp t ht i).2.2.2) (hs t ht)
      (fun i x hx => ((hPprod t ht i t (htJ t ht) x
        (by simpa only [Metric.mem_ball, dist_eq_norm] using hx)).comp x
          (contDiffAt_const.prodMk contDiffAt_id)).of_le (by norm_num))
      (fun i x hx => (hv i x hx).differentiableAt (by simp))
      (fun i x hx => hstreamProd t ht i t (htJ t ht) x
        (by simpa only [Metric.mem_ball, dist_eq_norm] using hx)) (hDA t ht)
    have hc : 32 / ell ^ 2 + A t ≤ C := by
      dsimp only [C, VarianceConcentration.stabilityConstant]
      linarith only [hsup t ht, hA₀]
    have hb' : |Q t + D t / 2| ≤ (32 / ell ^ 2 + A t) * I t := by
      simpa only [Q, D, I, Fin.sum_univ_two, div_eq_mul_inv, one_div, mul_comm, one_mul] using hb.2
    exact hb'.trans (mul_le_mul_of_nonneg_right hc (hI0 t ht))
  have hvariance (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : I t ≤ 4 * η ^ 2 + e * D t := by
    have hv := VarianceDeficit.sum_variance_le_source hη hηR (fun i => μ i t)
      (fun i => (hp t ht i).1) (fun i => (hp t ht i).2.2.1) (hh t ht)
      (fun i => (hp t ht i).2.2.2) (hs t ht)
    simpa only [I, D, e, Fintype.card_fin, Nat.cast_ofNat, mul_assoc, mul_comm, mul_left_comm,
      show (2 : ℝ) * 2 = 4 by norm_num] using hv
  have hstreamSupport (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ∀ᵐ x ∂(volume : Measure Plane), μ 0 t x - μ 1 t x ≠ 0 →
        perp (gradient (fun y : Plane => P (t, y)) x) = exterior μ u t x := by
    filter_upwards [hTube 0 t ht, hTube 1 t ht] with x h0 h1
    intro hn
    have hx : (t, x) ∈ K := by
      by_cases hz : μ 0 t x = 0
      · exact h1 (by intro hz1; apply hn; rw [hz, hz1, sub_self])
      · exact h0 hz
    exact hstream (t, x) (hKS hx)
  have hQlaw := energy_transport_local hT η μ μ₀ hflow htransport h1 hTop hpos hmass hc hμ hu hU hspeed
    hK hS hKS (hP.of_le (by norm_num)) hTube hCenters hstreamSupport
    (fun t ht i => hstream (t, centers μ i t) (hKS (hCenters t ht i))) hell hsep
  have hk0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ k t :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => add_nonneg (hA0 t ht) (hB0 t ht)
  have hkb : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), k t ≤ budget A B H t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    dsimp only [k, budget]
    linarith only [hH0 t ht, sq_nonneg (H t)]
  have hki : Integrable k ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    hbudgeti.mono_nonneg (hA.add hB) hk0 hkb
  have hKbound : (∫ t in 0..T, k t) ≤ 1 := by
    have hh := integral_mono_ae hki hbudgeti hkb
    have hi : (∫ t in 0..T, k t) ≤ ∫ t in 0..T, budget A B H t := by
      simpa only [intervalIntegral.integral_of_le hT.le, integral_Icc_eq_integral_Ioc] using hh
    exact hi.trans (hbudget.trans hδ1)
  have hrate : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), |q t| ≤ G * k t * I t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t htm
    have ht := Ioo_subset_Icc_self htm
    have hb := transported_rate_bound_at hT hflow htransport h1 hTop hpos hmass ht
      (hJ t ht) (htJ t ht) hR hell (hsep t ht)
      (hRell.trans (by linarith [hsep t ht])) (hA0 t ht) (hB0 t ht) (hs t ht)
      (fun i => hV.mono (hJS t ht i))
      (fun i s hsJ x hx => hdiv (s, x) (hJS t ht i ⟨hsJ, hx⟩))
      (hPprod t ht) (hstreamProd t ht) (hDB t ht) (hcross t ht)
    simpa only [q, G, k, I, Fin.sum_univ_two] using hb.2
  have hzero (i : Fin 2) : μ i 0 =ᵐ[volume] μ₀ i := by
    filter_upwards [hflow.trajectories, htransport i 0 ⟨le_rfl, hT.le⟩] with x hx ht
    rwa [hx.2.1] at ht
  have hinit' (i : Fin 2) : variance (μ i 0) + deficit η (μ i 0) ≤ Cinit * η ^ 2 := by
    rw [(VarianceConcentration.variance_deficit_congr (hzero i) η).1,
      (VarianceConcentration.variance_deficit_congr (hzero i) η).2]
    exact hinit i
  have hID : I 0 + D 0 ≤ 2 * Cinit * η ^ 2 := by
    have hh := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hinit' i
    simpa only [I, D, ← Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc] using hh
  have hQ0 : |Q 0| ≤ N * η ^ 2 := by
    have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
    have hb : |Q 0| ≤ C * I 0 + D 0 / 2 := by
      calc
        _ = |(Q 0 + D 0 / 2) - D 0 / 2| := by congr 1; abel
        _ ≤ |Q 0 + D 0 / 2| + |D 0 / 2| := abs_sub _ _
        _ ≤ C * I 0 + D 0 / 2 := by
          rw [abs_of_nonneg (div_nonneg (hD0 0 ht0) (by norm_num))]
          exact add_le_add (hstatic 0 ht0) le_rfl
    calc
      _ ≤ (C + 1 / 2) * (I 0 + D 0) := hb.trans (by nlinarith [mul_nonneg hC (hD0 0 ht0), hI0 0 ht0])
      _ ≤ (C + 1 / 2) * (2 * Cinit * η ^ 2) := mul_le_mul_of_nonneg_left hID (by linarith only [hC])
      _ = N * η ^ 2 := by dsimp only [N]; ring_nf
  have hc := VarianceDeficitClosure.closure hT.le hQlaw.2.1 hQlaw.2.2.1 hki hk0
    (by norm_num : (0 : ℝ) ≤ 4) hC hG.le (by norm_num : (0 : ℝ) ≤ 1) hN
    (hsmall η hη hηη).1 (hsmall η hη hηη).2.1 (hsmall η hη hηη).2.2
    hI0 hD0 hvariance hstatic hrate hQ0 hKbound
  refine ⟨hQlaw, fun t ht => ⟨?_, fun i => ⟨hIp t ht i, hDp t ht i⟩⟩⟩
  have hb := (hc.2 t ht).2.2.2.2
  have hb' : I t + D t + |Q t| ≤ (boundConstant ell A₀ Cinit - 1) * η ^ 2 := by
    convert! hb using 1
    dsimp only [boundConstant, C, G, N]
    ring_nf
  rw [Finset.sum_add_distrib]
  exact hb'.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg η))

end EulerLean.Patch.NeutralPairVarianceConcentration
