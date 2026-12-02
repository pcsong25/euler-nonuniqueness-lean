import EulerLean.Patch.LogEnergyLayerCake
import EulerLean.Patch.BallRearrangement

/-!
# Actual logarithmic upper-distance tails

Source: Section 7.1, PDF p.75 (extracted lines 5440--5465). The lower tail
cutoff is positive, so there is no singularity at the diagonal. We prove
absolute three-variable integrability before Fubini and evaluate the radial
primitive only on a compact interval bounded away from zero. Compact
essential support then removes the auxiliary upper cutoff.

The tail identity does not require rearrangement. A deficit lower bound
must additionally use the proved ball-kernel comparison; no such comparison
is assumed as a surrogate for its proof.
-/

noncomputable section
namespace EulerLean.Patch.LogDeficitTail

open Set Filter MeasureTheory Measure DistanceDistribution LogEnergyIntegrability LogEnergyLayerCake
open scoped ENNReal Topology Interval

/-- The literal source log-plus of a pair distance divided by a positive cutoff. -/
def logPlus (a d : ℝ) : ℝ := max 0 (Real.log (d / a))

def logTailDensity (μ : Plane → ℝ) (a : ℝ) (q : Plane × Plane) : ℝ :=
  logPlus a ‖q.1 - q.2‖ * (μ q.1 * μ q.2)

/-- The complement of the strict-distance ball includes its boundary. -/
def tailPairDensity (μ : Plane → ℝ) (r : ℝ) : Plane × Plane → ℝ :=
  (pairSet r)ᶜ.indicator (fun q => μ q.1 * μ q.2)

def tailInteraction (μ : Plane → ℝ) (a D : ℝ) (z : ℝ × (Plane × Plane)) : ℝ :=
  (Ioo a D).indicator (fun r => r⁻¹) z.1 * tailPairDensity μ z.1 z.2

theorem integrable_tailPairDensity {μ : Plane → ℝ} (h1 : MemLp μ 1 volume) (r : ℝ) :
    Integrable (tailPairDensity μ r) (volume.prod volume) :=
  ((memLp_one_iff_integrable.mp h1).mul_prod (memLp_one_iff_integrable.mp h1)).indicator
    (measurableSet_pairSet r).compl

theorem integral_tailPairDensity {μ : Plane → ℝ} (h1 : MemLp μ 1 volume)
    (hmass : (∫ x : Plane, μ x) = 1) (r : ℝ) :
    (∫ q : Plane × Plane, tailPairDensity μ r q ∂(volume.prod volume)) = 1 - distanceMass μ r := by
  have he : (fun q : Plane × Plane => pairDensity μ r q + tailPairDensity μ r q) =
      fun q => μ q.1 * μ q.2 := by
    funext q
    by_cases hq : q ∈ pairSet r
    · simp only [pairDensity, tailPairDensity, indicator_of_mem hq,
        indicator_of_notMem (notMem_compl_iff.mpr hq), add_zero]
    · have hqc : q ∈ (pairSet r)ᶜ := hq
      simp only [pairDensity, tailPairDensity, indicator_of_notMem hq,
        indicator_of_mem hqc, zero_add]
  have hi := integral_add (integrable_pairDensity h1 r) (integrable_tailPairDensity h1 r)
  rw [he, integral_prod_mul, hmass, one_mul] at hi
  change 1 = distanceMass μ r + _ at hi
  linarith

/-- Genuine integrability of inverse radius on the finite interval above `a>0`. -/
theorem integrable_interval_inv {a D : ℝ} (ha : 0 < a) :
    Integrable ((Ioo a D).indicator (fun r : ℝ => r⁻¹)) volume := by
  have hs : Icc a D ⊆ ({0} : Set ℝ)ᶜ := by
    intro r hr
    simp only [mem_compl_iff, mem_singleton_iff]
    exact ne_of_gt (ha.trans_le hr.1)
  have hi : IntegrableOn (fun r : ℝ => r⁻¹) (Ioo a D) volume :=
    ((continuousOn_inv₀.mono hs).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  exact hi.integrable_indicator measurableSet_Ioo

/-- Absolute triple integrability precedes ALL changes of integration order. -/
theorem integrable_tailInteraction {μ : Plane → ℝ} (h1 : MemLp μ 1 volume)
    {a D : ℝ} (ha : 0 < a) :
    Integrable (tailInteraction μ a D)
      ((volume : Measure ℝ).prod ((volume : Measure Plane).prod volume)) := by
  have hμ := memLp_one_iff_integrable.mp h1
  have hb := (integrable_interval_inv (D := D) ha).mul_prod (hμ.mul_prod hμ)
  have hs : MeasurableSet {z : ℝ × (Plane × Plane) | z.1 ≤ ‖z.2.1 - z.2.2‖} :=
    (isClosed_le continuous_fst (continuous_snd.fst.sub continuous_snd.snd).norm).measurableSet
  apply (hb.indicator hs).congr
  apply Eventually.of_forall
  intro z
  by_cases hz : z.1 ≤ ‖z.2.1 - z.2.2‖
  · have hq : z.2 ∈ (pairSet z.1)ᶜ := not_lt.mpr hz
    have hzc : z ∈ {w : ℝ × (Plane × Plane) | w.1 ≤ ‖w.2.1 - w.2.2‖} := hz
    simp only [tailInteraction, tailPairDensity, indicator_of_mem hq, indicator_of_mem hzc]
  · have hq : z.2 ∉ (pairSet z.1)ᶜ := not_not.mpr (lt_of_not_ge hz)
    have hzc : z ∉ {w : ℝ × (Plane × Plane) | w.1 ≤ ‖w.2.1 - w.2.2‖} := hz
    simp only [tailInteraction, tailPairDensity, indicator_of_notMem hq,
      indicator_of_notMem hzc, mul_zero]

theorem integral_tailInteraction {μ : Plane → ℝ} (h1 : MemLp μ 1 volume)
    (hmass : (∫ x : Plane, μ x) = 1) (a D r : ℝ) :
    (∫ q : Plane × Plane, tailInteraction μ a D (r, q) ∂(volume.prod volume)) =
      (Ioo a D).indicator (fun r => (1 - distanceMass μ r) / r) r := by
  change (∫ q : Plane × Plane, (Ioo a D).indicator (fun r => r⁻¹) r * tailPairDensity μ r q
    ∂(volume.prod volume)) = _
  rw [integral_const_mul, integral_tailPairDensity h1 hmass]
  by_cases hr : r ∈ Ioo a D
  · simp only [indicator_of_mem hr, div_eq_mul_inv, mul_comm]
  · simp only [indicator_of_notMem hr, zero_mul]

/-- Pointwise radial FTC, including zero distance where the log-plus is zero. -/
theorem tailInteraction_point {μ : Plane → ℝ} {a D : ℝ} (ha : 0 < a)
    (q : Plane × Plane) (hdD : ‖q.1 - q.2‖ < D) :
    Integrable (fun r : ℝ => tailInteraction μ a D (r, q)) volume ∧
      (∫ r : ℝ, tailInteraction μ a D (r, q)) = logTailDensity μ a q := by
  let d := ‖q.1 - q.2‖
  by_cases had : a < d
  · have he : (fun r : ℝ => tailInteraction μ a D (r, q)) =
        (Ioc a d).indicator (fun r => r⁻¹ * (μ q.1 * μ q.2)) := by
      funext r
      by_cases hr : r ∈ Ioc a d
      · have hri : r ∈ Ioo a D := ⟨hr.1, hr.2.trans_lt hdD⟩
        have hq : q ∈ (pairSet r)ᶜ := not_lt.mpr hr.2
        simp only [tailInteraction, tailPairDensity, indicator_of_mem hri,
          indicator_of_mem hq, indicator_of_mem hr]
      · by_cases hri : r ∈ Ioo a D
        · have hq : q ∉ (pairSet r)ᶜ := by
            change ¬¬‖q.1 - q.2‖ < r
            exact not_not.mpr (lt_of_not_ge (fun h => hr ⟨hri.1, h⟩))
          simp only [tailInteraction, tailPairDensity, indicator_of_mem hri,
            indicator_of_notMem hq, mul_zero, indicator_of_notMem hr]
        · simp only [tailInteraction, indicator_of_notMem hri, zero_mul, indicator_of_notMem hr]
    have hs : Icc a d ⊆ ({0} : Set ℝ)ᶜ := by
      intro r hr
      simp only [mem_compl_iff, mem_singleton_iff]
      exact ne_of_gt (ha.trans_le hr.1)
    have hi : IntegrableOn (fun r : ℝ => r⁻¹) (Ioc a d) volume :=
      ((continuousOn_inv₀.mono hs).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hip : IntegrableOn (fun r : ℝ => r⁻¹ * (μ q.1 * μ q.2)) (Ioc a d) volume := hi.mul_const _
    refine ⟨he.symm ▸ hip.integrable_indicator measurableSet_Ioc, ?_⟩
    rw [he, integral_indicator measurableSet_Ioc, integral_mul_const,
      ← intervalIntegral.integral_of_le had.le, integral_inv_of_pos ha (ha.trans had)]
    have hlog : 0 ≤ Real.log (d / a) := (Real.log_pos ((one_lt_div ha).mpr had)).le
    change Real.log (d / a) * (μ q.1 * μ q.2) = max 0 (Real.log (d / a)) * (μ q.1 * μ q.2)
    rw [max_eq_right hlog]
  · have hda : d ≤ a := le_of_not_gt had
    have he : (fun r : ℝ => tailInteraction μ a D (r, q)) = 0 := by
      funext r
      by_cases hr : r ∈ Ioo a D
      · have hq : q ∉ (pairSet r)ᶜ := not_not.mpr (hda.trans_lt hr.1)
        simp only [tailInteraction, tailPairDensity, indicator_of_mem hr,
          indicator_of_notMem hq, mul_zero, Pi.zero_apply]
      · simp only [tailInteraction, indicator_of_notMem hr, zero_mul, Pi.zero_apply]
    have hlog : Real.log (d / a) ≤ 0 :=
      Real.log_nonpos (div_nonneg (norm_nonneg _) ha.le) ((div_le_one ha).mpr hda)
    rw [he]
    refine ⟨integrable_zero _ _ _, ?_⟩
    change (∫ _r : ℝ, (0 : ℝ)) = max 0 (Real.log (d / a)) * (μ q.1 * μ q.2)
    rw [integral_zero, max_eq_left hlog, zero_mul]


/-- The source log-plus tail identity, with actual absolute integrability of
BOTH the radius integral and the whole-plane pair density. Only L1, unit mass
and compact essential support are needed; the positive cutoff removes the pole. -/
theorem tail_identity {μ : Plane → ℝ} (h1 : MemLp μ 1 volume)
    (hmass : (∫ x : Plane, μ x) = 1) {R a : ℝ} (ha : 0 < a)
    (hsupport : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → μ x = 0) :
    IntegrableOn (fun r : ℝ => (1 - distanceMass μ r) / r) (Ioi a) volume ∧
      Integrable (logTailDensity μ a) (volume.prod volume) ∧
      (∫ r : ℝ in Ioi a, (1 - distanceMass μ r) / r) =
        ∫ q : Plane × Plane, logTailDensity μ a q ∂(volume.prod volume) := by
  let D := max a (2 * R) + 1
  have haD : a < D := by dsimp [D]; linarith [le_max_left a (2 * R)]
  have hRD : 2 * R < D := by dsimp [D]; linarith [le_max_right a (2 * R)]
  let f : ℝ → ℝ := fun r => (1 - distanceMass μ r) / r
  have hH := integrable_tailInteraction (D := D) h1 ha
  have hinner : ∀ᵐ q : Plane × Plane ∂(volume.prod volume),
      (∫ r : ℝ, tailInteraction μ a D (r, q)) = logTailDensity μ a q := by
    filter_upwards [quasiMeasurePreserving_fst.ae hsupport,
      quasiMeasurePreserving_snd.ae hsupport] with q hx hy
    by_cases hz : μ q.1 * μ q.2 = 0
    · have hzero (r : ℝ) : tailInteraction μ a D (r, q) = 0 := by
        by_cases hq : q ∈ (pairSet r)ᶜ
        · simp only [tailInteraction, tailPairDensity, indicator_of_mem hq, hz, mul_zero]
        · simp only [tailInteraction, tailPairDensity, indicator_of_notMem hq, mul_zero]
      simp only [hzero, integral_zero, logTailDensity, hz, mul_zero]
    · have hxR : ‖q.1‖ ≤ R := by
        have hm : q.1 ∈ Metric.closedBall (0 : Plane) R := by_contra fun hn => hz (by rw [hx hn, zero_mul])
        simpa only [Metric.mem_closedBall, dist_zero_right] using hm
      have hyR : ‖q.2‖ ≤ R := by
        have hm : q.2 ∈ Metric.closedBall (0 : Plane) R := by_contra fun hn => hz (by rw [hy hn, mul_zero])
        simpa only [Metric.mem_closedBall, dist_zero_right] using hm
      exact (tailInteraction_point ha q
        (((norm_sub_le _ _).trans (by linarith)).trans_lt hRD)).2
  have hlogi := hH.integral_prod_right.congr hinner
  have hnear : Integrable ((Ioo a D).indicator f) volume :=
    hH.integral_prod_left.congr (Eventually.of_forall (integral_tailInteraction h1 hmass a D))
  have hfar (r : ℝ) (hr : r ∈ Ioi a) (hrD : r ∉ Ioo a D) : f r = 0 := by
    have hDr : D ≤ r := le_of_not_gt (fun h => hrD ⟨hr, h⟩)
    change (1 - distanceMass μ r) / r = 0
    rw [distanceMass_eq_one_of_support h1 hmass hsupport (hRD.trans_le hDr), sub_self, zero_div]
  have heq : f =ᵐ[(volume : Measure ℝ).restrict (Ioi a)] (Ioo a D).indicator f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    by_cases hrD : r ∈ Ioo a D
    · rw [indicator_of_mem hrD]
    · rw [indicator_of_notMem hrD, hfar r hr hrD]
  have hfi : IntegrableOn f (Ioi a) volume :=
    (hnear.mono_measure Measure.restrict_le_self).congr heq.symm
  have hrestrict : (∫ r : ℝ in Ioi a, f r) = ∫ r : ℝ in Ioo a D, f r := by
    rw [integral_congr_ae heq, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
  have hfinite : (∫ r : ℝ in Ioo a D, f r) =
      ∫ q : Plane × Plane, logTailDensity μ a q ∂(volume.prod volume) := by
    rw [← integral_indicator measurableSet_Ioo]
    calc
      _ = ∫ r : ℝ, ∫ q : Plane × Plane, tailInteraction μ a D (r, q) ∂(volume.prod volume) :=
        integral_congr_ae (Eventually.of_forall fun r => (integral_tailInteraction h1 hmass a D r).symm)
      _ = ∫ q : Plane × Plane, (∫ r : ℝ, tailInteraction μ a D (r, q)) ∂(volume.prod volume) :=
        integral_integral_swap (f := fun r (q : Plane × Plane) => tailInteraction μ a D (r, q)) hH
      _ = _ := integral_congr_ae hinner
  exact ⟨hfi, hlogi, hrestrict.trans hfinite⟩


/-- The source p.75 lower bound, with the TRUE proved general ball-kernel
rearrangement theorem discharging all distribution comparisons. The exact
height derives L-infinity, so no finite-energy or tail premise is added. -/
theorem logTail_le_deficit {η : ℝ} (hη : 0 < η) {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume)
    (h0 : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x)
    (hM : ∀ᵐ x ∂(volume : Measure Plane), μ x ≤ (Real.pi * η ^ 2)⁻¹)
    (hmass : (∫ x : Plane, μ x) = 1) {R : ℝ}
    (hsupport : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → μ x = 0) :
    Integrable (logTailDensity μ (2 * η)) (volume.prod volume) ∧
      (∫ q : Plane × Plane, logTailDensity μ (2 * η) q ∂(volume.prod volume)) ≤
        selfEnergy (DiskDensity.density η) - selfEnergy μ := by
  have ha : 0 < 2 * η := by positivity
  obtain ⟨_, hPair, hTail⟩ := tail_identity h1 hmass ha hsupport
  have hTop : MemLp μ ⊤ volume := memLp_top_of_bound h1.aestronglyMeasurable
    ((Real.pi * η ^ 2)⁻¹) ((h0.and hM).mono fun x hx => by
      simpa only [Real.norm_of_nonneg hx.1] using hx.2)
  have hFull := disk_deficit_eq_layer_integral hη h1 hTop h0 hmass hsupport
  let f : ℝ → ℝ := fun r => (distanceMass (DiskDensity.density η) r - distanceMass μ r) / r
  have hn : (0 : ℝ → ℝ) ≤ᵐ[(volume : Measure ℝ).restrict (Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact div_nonneg (sub_nonneg.mpr
      (BallRearrangement.distanceMass_le_disk hη h1 h0 hM hmass hsupport r)) hr.le
  have hle : (∫ r : ℝ in Ioi (2 * η), f r) ≤ ∫ r : ℝ in Ioi (0 : ℝ), f r :=
    setIntegral_mono_set hFull.1 hn (Eventually.of_forall fun r hr => ha.trans hr)
  have heq : (∫ r : ℝ in Ioi (2 * η), f r) =
      ∫ r : ℝ in Ioi (2 * η), (1 - distanceMass μ r) / r := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    dsimp [f]
    rw [distanceMass_disk_eq_one hη hr.le]
  refine ⟨hPair, ?_⟩
  calc
    _ = ∫ r : ℝ in Ioi (2 * η), (1 - distanceMass μ r) / r := hTail.symm
    _ = ∫ r : ℝ in Ioi (2 * η), f r := heq.symm
    _ ≤ ∫ r : ℝ in Ioi (0 : ℝ), f r := hle
    _ = _ := hFull.2.symm

end EulerLean.Patch.LogDeficitTail
