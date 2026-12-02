import EulerLean.Patch.DistanceDistribution

/-!
# Actual distance-distribution layer integrals for logarithmic energy

Source: Section 7.1, PDF p.75. The scalar layer integrals and the actual
three-variable integrands are proved absolutely integrable before Fubini.
The logarithmic energy has the source's minus sign and no 1/(2*pi).
No higher-dimensional Riesz/Brascamp--Lieb--Luttinger rearrangement theorem
was found in the locked mathlib or pinned read-only private library. Thus
no ordering of the distributions, nor nonnegativity of a rearrangement
deficit, is assumed or asserted here.
-/

noncomputable section

namespace EulerLean.Patch.LogEnergyLayerCake

open Set Filter MeasureTheory Measure DistanceDistribution LogEnergyIntegrability
open scoped ENNReal Topology Interval

theorem integrableOn_distanceMass_div {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (h0 : ∀ᵐ x ∂volume, 0 ≤ μ x) (hmass : (∫ x : Plane, μ x) = 1) (D : ℝ) :
    IntegrableOn (fun r : ℝ => distanceMass μ r / r) (Ioo (0 : ℝ) D) volume := by
  let C := Real.pi * (eLpNorm μ ⊤ volume).toReal
  have hi : IntegrableOn (fun r : ℝ => C * r) (Ioo (0 : ℝ) D) volume :=
    ((continuous_const.mul continuous_id).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  apply hi.mono' ((measurable_distanceMass h1 h0).div measurable_id).aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  change ‖distanceMass μ r / r‖ ≤ C * r
  rw [Real.norm_of_nonneg (div_nonneg (distanceMass_nonneg h0 r) hr.1.le)]
  apply (div_le_iff₀ hr.1).mpr
  exact (distanceMass_le_small_radius h1 hTop h0 hmass hr.1).trans_eq (by dsimp [C]; ring)

def truncatedInteraction (μ : Plane → ℝ) (D : ℝ) (z : ℝ × (Plane × Plane)) : ℝ :=
  (Ioo (0 : ℝ) D).indicator (fun r => r⁻¹) z.1 * pairDensity μ z.1 z.2

theorem aestronglyMeasurable_truncatedInteraction {μ : Plane → ℝ} (h1 : MemLp μ 1 volume) (D : ℝ) :
    AEStronglyMeasurable (truncatedInteraction μ D)
      ((volume : Measure ℝ).prod ((volume : Measure Plane).prod volume)) := by
  have hμ := (memLp_one_iff_integrable.mp h1).aestronglyMeasurable
  have hbase := hμ.comp_fst.mul hμ.comp_snd
  have hset : MeasurableSet {z : ℝ × (Plane × Plane) | ‖z.2.1 - z.2.2‖ < z.1} :=
    (isOpen_lt (continuous_snd.fst.sub continuous_snd.snd).norm continuous_fst).measurableSet
  have hpair : AEStronglyMeasurable (fun z : ℝ × (Plane × Plane) => pairDensity μ z.1 z.2)
      ((volume : Measure ℝ).prod ((volume : Measure Plane).prod volume)) := by
    convert hbase.comp_snd.indicator hset using 1
    funext z
    rfl
  exact ((measurable_inv.indicator measurableSet_Ioo).comp measurable_fst).aestronglyMeasurable.mul hpair

theorem integral_truncatedInteraction (μ : Plane → ℝ) (D r : ℝ) :
    (∫ q : Plane × Plane, truncatedInteraction μ D (r, q) ∂(volume.prod volume)) =
      (Ioo (0 : ℝ) D).indicator (fun r => distanceMass μ r / r) r := by
  change (∫ q : Plane × Plane, (Ioo (0 : ℝ) D).indicator (fun r => r⁻¹) r *
    pairDensity μ r q ∂(volume.prod volume)) = _
  rw [integral_const_mul]
  by_cases hr : r ∈ Ioo (0 : ℝ) D
  · simp only [indicator_of_mem hr, distanceMass, div_eq_mul_inv, mul_comm]
  · simp only [indicator_of_notMem hr, zero_mul]

theorem integral_norm_truncatedInteraction {μ : Plane → ℝ}
    (h0 : ∀ᵐ x ∂volume, 0 ≤ μ x) (D r : ℝ) :
    (∫ q : Plane × Plane, ‖truncatedInteraction μ D (r, q)‖ ∂(volume.prod volume)) =
      (Ioo (0 : ℝ) D).indicator (fun r => distanceMass μ r / r) r := by
  have hn : ∀ᵐ q : Plane × Plane ∂(volume.prod volume), 0 ≤ truncatedInteraction μ D (r, q) := by
    filter_upwards [ae_pairDensity_nonneg h0 r] with q hq
    exact mul_nonneg (indicator_nonneg (fun s hs => inv_nonneg.mpr hs.1.le) r) hq
  rw [integral_congr_ae (hn.mono fun q hq => Real.norm_of_nonneg hq)]
  exact integral_truncatedInteraction μ D r

/-- The small-radius quadratic distribution estimate proves genuine
absolute triple integrability before exchanging the layer and space integrals. -/
theorem integrable_truncatedInteraction {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (h0 : ∀ᵐ x ∂volume, 0 ≤ μ x) (hmass : (∫ x : Plane, μ x) = 1) (D : ℝ) :
    Integrable (truncatedInteraction μ D)
      ((volume : Measure ℝ).prod ((volume : Measure Plane).prod volume)) := by
  apply (integrable_prod_iff (aestronglyMeasurable_truncatedInteraction h1 D)).mpr
  refine ⟨Eventually.of_forall (fun r => ?_), ?_⟩
  · change Integrable (fun q => (Ioo (0 : ℝ) D).indicator (fun r => r⁻¹) r * pairDensity μ r q) _
    exact (integrable_pairDensity h1 r).const_mul _
  have hi := (integrableOn_distanceMass_div h1 hTop h0 hmass D).integrable_indicator measurableSet_Ioo
  simpa only [integral_norm_truncatedInteraction h0] using hi

theorem layer_integral_eq_iterated {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (h0 : ∀ᵐ x ∂volume, 0 ≤ μ x) (hmass : (∫ x : Plane, μ x) = 1) (D : ℝ) :
    (∫ r : ℝ in Ioo (0 : ℝ) D, distanceMass μ r / r) =
      ∫ q : Plane × Plane, (∫ r : ℝ, truncatedInteraction μ D (r, q)) ∂(volume.prod volume) := by
  rw [← integral_indicator measurableSet_Ioo]
  calc
    _ = ∫ r : ℝ, ∫ q : Plane × Plane, truncatedInteraction μ D (r, q) ∂(volume.prod volume) :=
      integral_congr_ae (Eventually.of_forall fun r => (integral_truncatedInteraction μ D r).symm)
    _ = _ := integral_integral_swap
      (f := fun r (q : Plane × Plane) => truncatedInteraction μ D (r, q))
      (integrable_truncatedInteraction h1 hTop h0 hmass D)

/-- The logarithmic primitive is used only on an interval bounded away
from zero, with actual integrability supplied independently first. -/
theorem truncatedInteraction_point {μ : Plane → ℝ} {D : ℝ} (q : Plane × Plane)
    (hd : 0 < ‖q.1 - q.2‖) (hdD : ‖q.1 - q.2‖ < D) :
    Integrable (fun r : ℝ => truncatedInteraction μ D (r, q)) volume ∧
      (∫ r : ℝ, truncatedInteraction μ D (r, q)) =
        (Real.log D - Real.log ‖q.1 - q.2‖) * (μ q.1 * μ q.2) := by
  let d := ‖q.1 - q.2‖
  have heq : (fun r : ℝ => truncatedInteraction μ D (r, q)) =
      (Ioo d D).indicator (fun r => r⁻¹ * (μ q.1 * μ q.2)) := by
    funext r
    by_cases hr : r ∈ Ioo d D
    · have hr0 : r ∈ Ioo (0 : ℝ) D := ⟨hd.trans hr.1, hr.2⟩
      have hq : q ∈ pairSet r := hr.1
      simp only [truncatedInteraction, indicator_of_mem hr0, pairDensity, indicator_of_mem hq, indicator_of_mem hr]
    · by_cases hr0 : r ∈ Ioo (0 : ℝ) D
      · have hq : q ∉ pairSet r := fun hq => hr ⟨hq, hr0.2⟩
        simp only [truncatedInteraction, indicator_of_mem hr0, pairDensity, indicator_of_notMem hq,
          mul_zero, indicator_of_notMem hr]
      · simp only [truncatedInteraction, indicator_of_notMem hr0, zero_mul, indicator_of_notMem hr]
  have hi : IntegrableOn (fun r : ℝ => r⁻¹) (Ioo d D) volume := by
    have hsub : Icc d D ⊆ ({0} : Set ℝ)ᶜ := by
      intro r hr
      simp only [mem_compl_iff, mem_singleton_iff]
      exact ne_of_gt (hd.trans_le hr.1)
    exact ((continuousOn_inv₀.mono hsub).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hip : IntegrableOn (fun r : ℝ => r⁻¹ * (μ q.1 * μ q.2)) (Ioo d D) volume := hi.mul_const _
  refine ⟨heq.symm ▸ hip.integrable_indicator measurableSet_Ioo, ?_⟩
  rw [heq, integral_indicator measurableSet_Ioo, integral_mul_const,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hdD.le,
    integral_inv_of_pos hd (hd.trans hdD), Real.log_div (hd.trans hdD).ne' hd.ne']

theorem ae_off_diagonal : ∀ᵐ q : Plane × Plane ∂(volume.prod volume), q.1 ≠ q.2 := by
  apply (ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  exact Eventually.of_forall fun x => ((volume : Measure Plane).ae_ne x).mono fun _ h => h.symm

/-- The source's negative logarithmic energy is recovered from actual
absolutely integrable layers; the diagonal is a genuine null set. -/
theorem layer_integral_eq_log_add_selfEnergy {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (h0 : ∀ᵐ x ∂volume, 0 ≤ μ x) (hmass : (∫ x : Plane, μ x) = 1)
    {R D : ℝ} (hsupport : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → μ x = 0) (_hD : 0 < D) (hdiam : 2 * R < D) :
    (∫ r : ℝ in Ioo (0 : ℝ) D, distanceMass μ r / r) = Real.log D + selfEnergy μ := by
  have hinner : ∀ᵐ q : Plane × Plane ∂(volume.prod volume),
      (∫ r : ℝ, truncatedInteraction μ D (r, q)) =
        Real.log D * (μ q.1 * μ q.2) - logKernel (q.1 - q.2) * μ q.1 * μ q.2 := by
    filter_upwards [ae_off_diagonal, quasiMeasurePreserving_fst.ae hsupport,
      quasiMeasurePreserving_snd.ae hsupport] with q hne hx hy
    by_cases hz : μ q.1 * μ q.2 = 0
    · have hp (r : ℝ) : pairDensity μ r q = 0 := by
        by_cases hq : q ∈ pairSet r
        · simp only [pairDensity, indicator_of_mem hq, hz]
        · simp only [pairDensity, indicator_of_notMem hq]
      simp only [truncatedInteraction, hp, mul_zero, integral_zero, mul_assoc, hz, sub_self]
    · have hxR : ‖q.1‖ ≤ R := by
        have hm : q.1 ∈ Metric.closedBall (0 : Plane) R := by_contra fun hn => hz (by rw [hx hn, zero_mul])
        simpa only [Metric.mem_closedBall, dist_zero_right] using hm
      have hyR : ‖q.2‖ ≤ R := by
        have hm : q.2 ∈ Metric.closedBall (0 : Plane) R := by_contra fun hn => hz (by rw [hy hn, mul_zero])
        simpa only [Metric.mem_closedBall, dist_zero_right] using hm
      have hdD : ‖q.1 - q.2‖ < D := ((norm_sub_le _ _).trans (by linarith)).trans_lt hdiam
      exact (truncatedInteraction_point q (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hdD).2.trans
        (by dsimp [logKernel]; ring)
  have hi := memLp_one_iff_integrable.mp h1
  have hlog := integrable_log_interaction h1 hTop hsupport
  rw [layer_integral_eq_iterated h1 hTop h0 hmass D, integral_congr_ae hinner,
    integral_sub ((hi.mul_prod hi).const_mul (Real.log D)) hlog, integral_const_mul,
    integral_prod_mul, hmass, one_mul, mul_one, selfEnergy]
  ring

/-- The signed source identity, with genuine absolute integrability in
radius. The common cutoff cancels by unit mass and both distributions
equal one beyond their actual essential-support diameters. No ordering
of the two distributions is required or concluded. -/
theorem selfEnergy_sub_eq_layer_integral {μ ν : Plane → ℝ}
    (hμ1 : MemLp μ 1 volume) (hμTop : MemLp μ ⊤ volume)
    (hμ0 : ∀ᵐ x ∂volume, 0 ≤ μ x) (hμmass : (∫ x : Plane, μ x) = 1)
    {Rμ : ℝ} (hμsupport : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) Rμ → μ x = 0)
    (hν1 : MemLp ν 1 volume) (hνTop : MemLp ν ⊤ volume)
    (hν0 : ∀ᵐ x ∂volume, 0 ≤ ν x) (hνmass : (∫ x : Plane, ν x) = 1)
    {Rν : ℝ} (hνsupport : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) Rν → ν x = 0) :
    IntegrableOn (fun r : ℝ => (distanceMass ν r - distanceMass μ r) / r) (Ioi (0 : ℝ)) volume ∧
      selfEnergy ν - selfEnergy μ =
        ∫ r : ℝ in Ioi (0 : ℝ), (distanceMass ν r - distanceMass μ r) / r := by
  let D := max 1 (max (2 * Rμ) (2 * Rν)) + 1
  have hD : 0 < D := by dsimp [D]; linarith [le_max_left (1 : ℝ) (max (2 * Rμ) (2 * Rν))]
  have hμD : 2 * Rμ < D := by
    dsimp [D]
    linarith [le_max_right (1 : ℝ) (max (2 * Rμ) (2 * Rν)), le_max_left (2 * Rμ) (2 * Rν)]
  have hνD : 2 * Rν < D := by
    dsimp [D]
    linarith [le_max_right (1 : ℝ) (max (2 * Rμ) (2 * Rν)), le_max_right (2 * Rμ) (2 * Rν)]
  let f : ℝ → ℝ := fun r => (distanceMass ν r - distanceMass μ r) / r
  have hμi := integrableOn_distanceMass_div hμ1 hμTop hμ0 hμmass D
  have hνi := integrableOn_distanceMass_div hν1 hνTop hν0 hνmass D
  have hnear : IntegrableOn f (Ioo (0 : ℝ) D) volume := by
    simpa only [Pi.sub_def, ← sub_div] using hνi.sub hμi
  have hfar (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) (hrD : r ∉ Ioo (0 : ℝ) D) : f r = 0 := by
    have hDr : D ≤ r := le_of_not_gt (fun h => hrD ⟨hr, h⟩)
    change (distanceMass ν r - distanceMass μ r) / r = 0
    rw [distanceMass_eq_one_of_support hμ1 hμmass hμsupport (hμD.trans_le hDr),
      distanceMass_eq_one_of_support hν1 hνmass hνsupport (hνD.trans_le hDr), sub_self, zero_div]
  have heq : f =ᵐ[(volume : Measure ℝ).restrict (Ioi (0 : ℝ))] (Ioo (0 : ℝ) D).indicator f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    by_cases hrD : r ∈ Ioo (0 : ℝ) D
    · rw [indicator_of_mem hrD]
    · rw [indicator_of_notMem hrD, hfar r hr hrD]
  have hfi : IntegrableOn f (Ioi (0 : ℝ)) volume :=
    ((hnear.integrable_indicator measurableSet_Ioo).mono_measure Measure.restrict_le_self).congr heq.symm
  have hrestrict : (∫ r : ℝ in Ioi (0 : ℝ), f r) = ∫ r : ℝ in Ioo (0 : ℝ) D, f r := by
    rw [integral_congr_ae heq, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
  have hidentity : (∫ r : ℝ in Ioo (0 : ℝ) D, f r) = selfEnergy ν - selfEnergy μ := by
    change (∫ r : ℝ in Ioo (0 : ℝ) D, (distanceMass ν r - distanceMass μ r) / r) = _
    simp_rw [sub_div]
    rw [integral_sub hνi hμi,
      layer_integral_eq_log_add_selfEnergy hν1 hνTop hν0 hνmass hνsupport hD hνD,
      layer_integral_eq_log_add_selfEnergy hμ1 hμTop hμ0 hμmass hμsupport hD hμD]
    ring
  exact ⟨hfi, (hrestrict.trans hidentity).symm⟩

/-- Specialization to the actual disk density gives the literal signed
logarithmic deficit representation of p.75. Its nonnegativity is a separate
rearrangement consequence, proved in `BallRearrangement`. -/
theorem disk_deficit_eq_layer_integral {η : ℝ} (hη : 0 < η) {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (h0 : ∀ᵐ x ∂volume, 0 ≤ μ x) (hmass : (∫ x : Plane, μ x) = 1)
    {R : ℝ} (hsupport : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → μ x = 0) :
    IntegrableOn (fun r : ℝ => (distanceMass (DiskDensity.density η) r - distanceMass μ r) / r)
      (Ioi (0 : ℝ)) volume ∧
      selfEnergy (DiskDensity.density η) - selfEnergy μ =
        ∫ r : ℝ in Ioi (0 : ℝ), (distanceMass (DiskDensity.density η) r - distanceMass μ r) / r := by
  apply selfEnergy_sub_eq_layer_integral h1 hTop h0 hmass hsupport
    (DiskDensity.memLp_density η 1) (DiskDensity.memLp_density η ⊤)
    (Eventually.of_forall (DiskDensity.density_nonneg η)) (DiskDensity.integral_density hη)
  exact Eventually.of_forall fun x hx => DiskDensity.density_of_notMem (fun h => hx (Metric.ball_subset_closedBall h))

end EulerLean.Patch.LogEnergyLayerCake
