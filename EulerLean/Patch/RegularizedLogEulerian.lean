import EulerLean.Patch.RegularizedLogTransport
import EulerLean.Euler.Invariants

/-!
# Actual Eulerian fixed-regularization logarithmic transport

Pair measure preservation and exact transport identify the actual label
energy with its Eulerian pair integral. The odd regularized differential
and a genuine absolutely integrable swap collapse the two-label rate to
twice the actual potential differential. No singular limit or cancellation
of a self-induced velocity is assumed.
-/

noncomputable section

namespace EulerLean.Patch.RegularizedLogEulerian

open Set Filter MeasureTheory Measure Euler LogPotentialGradient TransportMoment
open RegularizedLogTransport
open scoped ENNReal Topology

def energyDensity (ε : ℝ) (ω : ℝ → Plane → ℝ) (t : ℝ) (q : Plane × Plane) : ℝ :=
  (ω t q.1 * ω t q.2) * regularizedLog ε (q.1 - q.2)

def energy (ε : ℝ) (ω : ℝ → Plane → ℝ) (t : ℝ) : ℝ :=
  ∫ q : Plane × Plane, energyDensity ε ω t q ∂pairVolume

def firstRateDensity (ε : ℝ) (w : Plane → ℝ) (v : Plane → Plane) (q : Plane × Plane) : ℝ :=
  (w q.1 * w q.2) * regularizedDifferential ε (q.1 - q.2) (v q.1)

def pairRateDensity (ε : ℝ) (w : Plane → ℝ) (v : Plane → Plane) (q : Plane × Plane) : ℝ :=
  (w q.1 * w q.2) * regularizedDifferential ε (q.1 - q.2) (v q.1 - v q.2)

def rate (ε : ℝ) (ω : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (t : ℝ) : ℝ :=
  2 * ∫ x : Plane, ω t x * (fderiv ℝ (regularizedPotential ε (ω t)) x) (u t x)

theorem regularizedDifferential_neg (ε : ℝ) (z : Plane) :
    regularizedDifferential ε (-z) = -regularizedDifferential ε z := by
  ext v
  simp only [regularizedDifferential, norm_neg, _root_.smul_apply,
    innerSL_apply_apply, inner_neg_left, _root_.neg_apply, smul_eq_mul]
  ring

/-- The two actual measure-preserving coordinate maps transfer a
weighted pair integral; exact transport is used on both labels. -/
theorem weighted_pair_transport {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (φ : Plane × Plane → ℝ) (hφ : AEStronglyMeasurable φ pairVolume)
    (hi : Integrable (fun q : Plane × Plane => (ω₀ q.1 * ω₀ q.2) *
      φ (X t q.1, X t q.2)) pairVolume) :
    Integrable (fun q : Plane × Plane => (ω t q.1 * ω t q.2) * φ q) pairVolume ∧
      (∫ q : Plane × Plane, (ω t q.1 * ω t q.2) * φ q ∂pairVolume) =
        ∫ q : Plane × Plane, (ω₀ q.1 * ω₀ q.2) * φ (X t q.1, X t q.2) ∂pairVolume := by
  have hm := (hflow.inverse_at t ht).measurePreserving
  have hmp := hm.prod hm
  have hw := ((Invariants.memLp_iff_at_every_time hflow htransport 1 t ht).mpr h1).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun q : Plane × Plane => (ω t q.1 * ω t q.2) * φ q) pairVolume :=
    (hw.comp_fst.mul hw.comp_snd).mul hφ
  have heq : (fun q : Plane × Plane => (ω t (X t q.1) * ω t (X t q.2)) *
      φ (X t q.1, X t q.2)) =ᵐ[pairVolume]
      (fun q => (ω₀ q.1 * ω₀ q.2) * φ (X t q.1, X t q.2)) := by
    filter_upwards [quasiMeasurePreserving_fst.ae (htransport t ht),
      quasiMeasurePreserving_snd.ae (htransport t ht)] with q hqa hqb
    rw [hqa, hqb]
  exact ⟨(hmp.integrable_comp hmeas).mp (hi.congr heq.symm),
    (integral_comp_measurePreserving hmp hmeas).symm.trans (integral_congr_ae heq)⟩

theorem energy_eq_labelEnergy {ε : ℝ} (hε : 0 < ε)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hc : HasCompactSupport ω₀)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable (energyDensity ε ω t) pairVolume ∧ energy ε ω t = labelEnergy ε X ω₀ t := by
  exact weighted_pair_transport hflow htransport h1 ht
    (fun q => regularizedLog ε (q.1 - q.2))
    ((contDiff_regularizedLog hε).continuous.comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    (integrable_labelEnergyDensity hε hflow (memLp_one_iff_integrable.mp h1) hc hU hspeed ht)

/-- A genuine absolute product majorant precedes the symmetric swap. -/
theorem integrable_firstRateDensity {ε : ℝ} (hε : 0 < ε)
    {w : Plane → ℝ} (h1 : MemLp w 1 volume) {v : Plane → Plane}
    (hv : AEStronglyMeasurable v volume) {U : ℝ} (hspeed : ∀ x : Plane, ‖v x‖ ≤ U) :
    Integrable (firstRateDensity ε w v) pairVolume := by
  have hd : AEStronglyMeasurable (fun q : Plane × Plane => regularizedDifferential ε (q.1 - q.2))
      pairVolume := (continuous_regularizedDifferential hε).comp_aestronglyMeasurable
    (measurable_fst.sub measurable_snd).aestronglyMeasurable
  have hm : AEStronglyMeasurable (firstRateDensity ε w v) pairVolume :=
    (h1.aestronglyMeasurable.comp_fst.mul h1.aestronglyMeasurable.comp_snd).mul
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hd.prodMk hv.comp_fst))
  apply (((memLp_one_iff_integrable.mp h1).norm.mul_prod
    (memLp_one_iff_integrable.mp h1).norm).const_mul (ε⁻¹ * U)).mono' hm
  exact Eventually.of_forall fun q => by
    change ‖(w q.1 * w q.2) * _‖ ≤ (ε⁻¹ * U) * (‖w q.1‖ * ‖w q.2‖)
    rw [norm_mul, norm_mul]
    have hb := ((regularizedDifferential ε (q.1 - q.2)).le_opNorm (v q.1)).trans
      (mul_le_mul (norm_regularizedDifferential_le hε _) (hspeed q.1)
        (norm_nonneg _) (inv_pos.mpr hε).le)
    exact (mul_le_mul_of_nonneg_left hb (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (mul_comm _ _)

theorem pairRateDensity_eq_sum (ε : ℝ) (w : Plane → ℝ) (v : Plane → Plane)
    (q : Plane × Plane) :
    pairRateDensity ε w v q = firstRateDensity ε w v q + firstRateDensity ε w v q.swap := by
  simp only [pairRateDensity, firstRateDensity, Prod.fst_swap, Prod.snd_swap,
    show q.2 - q.1 = -(q.1 - q.2) by abel, regularizedDifferential_neg,
    _root_.neg_apply, map_sub]
  ring

/-- Actual Fubini and evaluation of the integrable operator-valued
differential identify the first half of the rate. -/
theorem firstRate_integral {ε : ℝ} (hε : 0 < ε)
    {w : Plane → ℝ} (h1 : MemLp w 1 volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → w x = 0)
    {v : Plane → Plane} (hv : AEStronglyMeasurable v volume)
    {U : ℝ} (hspeed : ∀ x : Plane, ‖v x‖ ≤ U) :
    Integrable (fun x : Plane => w x * (fderiv ℝ (regularizedPotential ε w) x) (v x)) volume ∧
      (∫ q : Plane × Plane, firstRateDensity ε w v q ∂pairVolume) =
        ∫ x : Plane, w x * (fderiv ℝ (regularizedPotential ε w) x) (v x) := by
  have hi := integrable_firstRateDensity hε h1 hv hspeed
  have heq (x : Plane) : (∫ y : Plane, firstRateDensity ε w v (x, y)) =
      w x * (fderiv ℝ (regularizedPotential ε w) x) (v x) := by
    rw [(hasFDerivAt_regularizedPotential h1 hs hε x).fderiv,
      ContinuousLinearMap.integral_apply (integrable_regularizedDifferential h1 hε x),
      ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      simp only [firstRateDensity, _root_.smul_apply, smul_eq_mul]
      ring
  exact ⟨hi.integral_prod_left.congr (Eventually.of_forall heq),
    (integral_prod _ hi).trans (integral_congr_ae (Eventually.of_forall heq))⟩

theorem pairRate_integral {ε : ℝ} (hε : 0 < ε)
    {w : Plane → ℝ} (h1 : MemLp w 1 volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → w x = 0)
    {v : Plane → Plane} (hv : AEStronglyMeasurable v volume)
    {U : ℝ} (hspeed : ∀ x : Plane, ‖v x‖ ≤ U) :
    Integrable (pairRateDensity ε w v) pairVolume ∧
      (∫ q : Plane × Plane, pairRateDensity ε w v q ∂pairVolume) =
        2 * ∫ x : Plane, w x * (fderiv ℝ (regularizedPotential ε w) x) (v x) := by
  have hi := integrable_firstRateDensity hε h1 hv hspeed
  have hj := measurePreserving_swap.integrable_comp_of_integrable hi
  have heq : pairRateDensity ε w v = fun q => firstRateDensity ε w v q + firstRateDensity ε w v q.swap :=
    funext (pairRateDensity_eq_sum ε w v)
  refine ⟨(hi.add hj).congr (Eventually.of_forall fun q => (congrFun heq q).symm), ?_⟩
  rw [heq]
  change (∫ q : Plane × Plane, firstRateDensity ε w v q +
    (firstRateDensity ε w v ∘ Prod.swap) q ∂pairVolume) = _
  have hswap : (∫ q : Plane × Plane, (firstRateDensity ε w v ∘ Prod.swap) q ∂pairVolume) =
      ∫ q : Plane × Plane, firstRateDensity ε w v q ∂pairVolume :=
    integral_comp_measurePreserving measurePreserving_swap hi.aestronglyMeasurable
  rw [integral_add hi hj, hswap, (firstRate_integral hε h1 hs hv hspeed).2]
  ring

/-- At a measurable physical velocity slice, actual pair measure
preservation identifies the label rate with the collapsed Eulerian rate. -/
theorem rate_eq_labelRate {ε : ℝ} (hε : 0 < ε)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → ω t x = 0)
    (hu : AEStronglyMeasurable (u t) volume)
    {U : ℝ} (hspeed : ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (pairRateDensity ε (ω t) (u t)) pairVolume ∧
      Integrable (fun x : Plane => ω t x *
        (fderiv ℝ (regularizedPotential ε (ω t)) x) (u t x)) volume ∧
      rate ε ω u t = labelRate ε u X ω₀ t := by
  have hω := (Invariants.memLp_iff_at_every_time hflow htransport 1 t ht).mpr h1
  have hp := pairRate_integral hε hω hs hu hspeed
  have hf := firstRate_integral hε hω hs hu hspeed
  have hm := (hflow.inverse_at t ht).measurePreserving
  have hmp := hm.prod hm
  have heq : (fun q : Plane × Plane => pairRateDensity ε (ω t) (u t) (X t q.1, X t q.2))
      =ᵐ[pairVolume] fun q => labelRateDensity ε u X ω₀ (t, q) := by
    filter_upwards [quasiMeasurePreserving_fst.ae (htransport t ht),
      quasiMeasurePreserving_snd.ae (htransport t ht)] with q hqa hqb
    simp only [pairRateDensity, labelRateDensity, extendedFlow_eq X ht, hqa, hqb]
  refine ⟨hp.1, hf.1, ?_⟩
  exact hp.2.symm.trans
    ((integral_comp_measurePreserving hmp hp.1.aestronglyMeasurable).symm.trans
      (integral_congr_ae heq))

/-- Joint velocity measurability supplies the genuine measurable
sections on one conull time set. Coarse transported support is derived
from the actual bounded-speed flow, rather than supplied for future time. -/
theorem rate_eq_labelRate_ae {ε : ℝ} (hε : 0 < ε)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hc : HasCompactSupport ω₀)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    ∀ᵐ t ∂timeMeasure,
      Integrable (pairRateDensity ε (ω t) (u t)) pairVolume ∧
        Integrable (fun x : Plane => ω t x *
          (fderiv ℝ (regularizedPotential ε (ω t)) x) (u t x)) volume ∧
        rate ε ω u t = labelRate ε u X ω₀ t := by
  obtain ⟨R, _, hs⟩ := coarse_support hflow htransport hc hU hspeed
  have hu' := hu
  rw [spacetimeVolume_eq_timeMeasure_prod] at hu'
  filter_upwards [hu'.prodMk_left, ae_restrict_mem measurableSet_Icc] with t hut ht
  apply rate_eq_labelRate (R := R) hε hflow htransport h1 ht ?_ hut (hspeed t ht)
  filter_upwards [hs t ht] with x hx
  exact fun hout => hx (fun hin => hout (Metric.ball_subset_closedBall hin))

/-- The fixed-epsilon Eulerian energy has its actual potential rate.
All pair and collapsed-rate integrabilities are derived before the time
integral and a.e. derivative conclusions. -/
theorem energy_transport {ε : ℝ} (hε : 0 < ε)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hc : HasCompactSupport ω₀)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (rate ε ω u) timeMeasure ∧
      AbsolutelyContinuousOnInterval (energy ε ω) 0 1 ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
        HasDerivAt (energy ε ω) (rate ε ω u t) t) ∧
      (∀ᵐ t ∂timeMeasure, Integrable (pairRateDensity ε (ω t) (u t)) pairVolume ∧
        Integrable (fun x : Plane => ω t x *
          (fderiv ℝ (regularizedPotential ε (ω t)) x) (u t x)) volume) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Integrable (energyDensity ε ω t) pairVolume ∧
        energy ε ω t = initialEnergy ε ω₀ + ∫ s in 0..t, rate ε ω u s := by
  have hlabel := labelEnergy_transport hε hflow (memLp_one_iff_integrable.mp h1) hc hu hU hspeed
  have hr := rate_eq_labelRate_ae hε hflow htransport h1 hc hu hU hspeed
  have hrEq : rate ε ω u =ᵐ[timeMeasure] labelRate ε u X ω₀ := hr.mono fun _ ht => ht.2.2
  have hrate : Integrable (rate ε ω u) timeMeasure := hlabel.1.congr hrEq.symm
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      energy ε ω t = initialEnergy ε ω₀ + ∫ s in 0..t, rate ε ω u s := by
    rw [(energy_eq_labelEnergy hε hflow htransport h1 hc hU hspeed ht).2,
      (hlabel.2.2.2 t ht).2]
    congr 1
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    exact (hrEq.filter_mono (ae_mono (Measure.restrict_mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl))).symm
  obtain ⟨hac, hd⟩ := regularity_of_integral_equation hrate heq
  exact ⟨hrate, hac, hd, hr.mono (fun _ ht => ⟨ht.1, ht.2.1⟩), fun t ht =>
    ⟨(energy_eq_labelEnergy hε hflow htransport h1 hc hU hspeed ht).1, heq t ht⟩⟩

/-- The actual potential integral converges at every observation point
of every physical time. Genuine pair Fubini then gives the usual single
integral representation of the same energy. -/
theorem energy_eq_integral_regularizedPotential {ε : ℝ} (hε : 0 < ε)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hc : HasCompactSupport ω₀)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∀ x : Plane, Integrable (fun y : Plane => ω t y * regularizedLog ε (x - y)) volume) ∧
      Integrable (fun x : Plane => ω t x * regularizedPotential ε (ω t) x) volume ∧
      energy ε ω t = ∫ x : Plane, ω t x * regularizedPotential ε (ω t) x := by
  obtain ⟨R, _, hs⟩ := coarse_support hflow htransport hc hU hspeed
  have hclosed : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → ω t x = 0 := by
    filter_upwards [hs t ht] with x hx
    exact fun hout => hx (fun hin => hout (Metric.ball_subset_closedBall hin))
  have hw := (Invariants.memLp_iff_at_every_time hflow htransport 1 t ht).mpr h1
  have hi := (energy_eq_labelEnergy hε hflow htransport h1 hc hU hspeed ht).1
  have heq (x : Plane) : (∫ y : Plane, energyDensity ε ω t (x, y)) =
      ω t x * regularizedPotential ε (ω t) x := by
    unfold regularizedPotential
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only [energyDensity]; ring)
  exact ⟨integrable_regularizedPotential hw hclosed hε,
    hi.integral_prod_left.congr (Eventually.of_forall heq),
    (integral_prod _ hi).trans (integral_congr_ae (Eventually.of_forall heq))⟩

end EulerLean.Patch.RegularizedLogEulerian
