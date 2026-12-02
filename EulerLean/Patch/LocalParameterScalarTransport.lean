import EulerLean.Patch.ParameterScalarTransport
import EulerLean.Patch.CompactScalarExtension
import EulerLean.Patch.SupportedExteriorEnergyCancellation

/-!
# Original local parameter-scalar transport

One genuine compact cutoff extends the provided local C1 scalar while
preserving its values and full first jets on the actual compact support
tube. The AC parameter is clamped ONLY for the measurable support graph;
it need not be measurable outside physical time. Actual joint density
measurability and that measurable graph justify the product-AE support
transfer before any original weighted jet is asserted integrable.
The returned scalar, derivatives, moments and FTC use ORIGINAL P, with
the SAME physical field and flow and only AC parameter regularity.
-/

noncomputable section
namespace EulerLean.Patch.LocalParameterScalarTransport

open Set Filter MeasureTheory Measure Euler TransportMoment ParameterScalarTransport
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def extendedParameter (a : ℝ → E) (t : ℝ) : E := a (projIcc 0 1 zero_le_one t)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem extendedParameter_eq (a : ℝ → E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    extendedParameter a t = a t := by
  simp only [extendedParameter, projIcc_of_mem zero_le_one ht]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem continuous_extendedParameter {a : ℝ → E} (ha : AbsolutelyContinuousOnInterval a 0 1) :
    Continuous (extendedParameter a) := by
  have hc : ContinuousOn a (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using ha.continuousOn
  exact hc.comp_continuous
    (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one)))
    (fun t => (projIcc 0 1 zero_le_one t).2)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The closed compact tube has a genuinely measurable preimage under
the continuous clamped parameter graph. The existing measurable-density
support lemma then applies; no unmeasurable per-time Fubini step is used. -/
theorem ae_support_tube {a : ℝ → E} (ha : AbsolutelyContinuousOnInterval a 0 1)
    {μ : ℝ → Plane → ℝ} {K : Set (E × Plane)} (hK : IsCompact K)
    (hμ : AEStronglyMeasurable (Function.uncurry μ) WeakEquation.spacetimeVolume)
    (hTube : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      μ t x ≠ 0 → (a t, x) ∈ K) :
    ∀ᵐ p ∂(timeMeasure.prod (volume : Measure Plane)), μ p.1 p.2 ≠ 0 → (a p.1, p.2) ∈ K := by
  let J : Set (ℝ × Plane) := (fun p => (extendedParameter a p.1, p.2)) ⁻¹' K
  have hJ : MeasurableSet J := (hK.isClosed.preimage
    (((continuous_extendedParameter ha).comp continuous_fst).prodMk continuous_snd)).measurableSet
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane), μ t x ≠ 0 → (t, x) ∈ J := by
    intro t ht
    simpa only [J, mem_preimage, extendedParameter_eq a ht] using hTube t ht
  filter_upwards [SupportedExteriorEnergyCancellation.ae_support_tube hJ hμ hs,
    quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with p hp ht
  simpa only [J, mem_preimage, extendedParameter_eq a ht] using hp

omit [FiniteDimensional ℝ E] in
/-- Weighted full-jet equality is product-AE for ANY direction, even
though ORIGINAL P is not assumed globally measurable or regular. -/
theorem weighted_fderiv_congr {P Q : E × Plane → ℝ} {a : ℝ → E}
    (ha : AbsolutelyContinuousOnInterval a 0 1) {μ : ℝ → Plane → ℝ}
    {K : Set (E × Plane)} (hK : IsCompact K)
    (hμ : AEStronglyMeasurable (Function.uncurry μ) WeakEquation.spacetimeVolume)
    (hTube : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      μ t x ≠ 0 → (a t, x) ∈ K)
    (hjet : EqOn (fderiv ℝ Q) (fderiv ℝ P) K) (d : ℝ × Plane → E × Plane) :
    (fun p => μ p.1 p.2 * fderiv ℝ Q (a p.1, p.2) (d p))
      =ᵐ[timeMeasure.prod (volume : Measure Plane)]
        (fun p => μ p.1 p.2 * fderiv ℝ P (a p.1, p.2) (d p)) := by
  filter_upwards [ae_support_tube ha hK hμ hTube] with p hp
  by_cases hz : μ p.1 p.2 = 0
  · simp only [hz, zero_mul]
  · rw [hjet (hp hz)]

/-- Genuine compact scalar extension preserves the actual values and
the full derivative on the entire original compact parameter tube. -/
theorem exists_extension {P : E × Plane → ℝ} {K S : Set (E × Plane)}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hP : ContDiffOn ℝ 1 P S) :
    ∃ Pe : E × Plane → ℝ, ContDiff ℝ 1 Pe ∧ EqOn Pe P K ∧
      EqOn (fderiv ℝ Pe) (fderiv ℝ P) K := by
  obtain ⟨_, Pe, _, _, _, _, _, _, hPe, _, _, _, hKN, _, hval, hjet⟩ :=
    CompactScalarExtension.exists_extension hK hS hKS hP
  exact ⟨Pe, hPe, hval.mono hKN, hjet.mono hKN⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem moment_eq_of_values {P Q : E × Plane → ℝ} {a : ℝ → E} {μ : ℝ → Plane → ℝ}
    {K : Set (E × Plane)} (hval : EqOn Q P K) {t : ℝ}
    (hTube : ∀ᵐ x ∂(volume : Measure Plane), μ t x ≠ 0 → (a t, x) ∈ K) :
    moment Q a μ t = moment P a μ t := by
  apply integral_congr_ae
  filter_upwards [hTube] with x hx
  by_cases hz : μ t x = 0
  · simp only [hz, zero_mul]
  · rw [hval (hx hz)]

omit [FiniteDimensional ℝ E] in
theorem rate_eq_of_jets {P Q : E × Plane → ℝ} {a : ℝ → E} {μ : ℝ → Plane → ℝ}
    {v : ℝ → Plane → Plane} {K : Set (E × Plane)}
    (hjet : EqOn (fderiv ℝ Q) (fderiv ℝ P) K) {t : ℝ}
    (hTube : ∀ᵐ x ∂(volume : Measure Plane), μ t x ≠ 0 → (a t, x) ∈ K) :
    rate Q a μ v t = rate P a μ v t := by
  apply integral_congr_ae
  filter_upwards [hTube] with x hx
  by_cases hz : μ t x = 0
  · simp only [differentialDensity, hz, zero_mul]
  · simp only [differentialDensity, hjet (hx hz)]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Actual weighted values agree product-AE without assuming that either
original scalar is globally measurable away from the support tube. -/
theorem weighted_value_congr {P Q : E × Plane → ℝ} {a : ℝ → E}
    (ha : AbsolutelyContinuousOnInterval a 0 1) {μ : ℝ → Plane → ℝ}
    {K : Set (E × Plane)} (hK : IsCompact K)
    (hμ : AEStronglyMeasurable (Function.uncurry μ) WeakEquation.spacetimeVolume)
    (hTube : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      μ t x ≠ 0 → (a t, x) ∈ K) (hval : EqOn Q P K) :
    (fun p : ℝ × Plane => μ p.1 p.2 * Q (a p.1, p.2))
      =ᵐ[timeMeasure.prod (volume : Measure Plane)]
        (fun p => μ p.1 p.2 * P (a p.1, p.2)) := by
  filter_upwards [ae_support_tube ha hK hμ hTube] with p hp
  by_cases hz : μ p.1 p.2 = 0
  · simp only [hz, zero_mul]
  · rw [hval (hp hz)]

/-- ORIGINAL local scalar and its actual full jet obey the parameter
material law. The extension is used only inside the proof. Parameter AC
alone supplies its genuine derivative L1, while the actual physical field,
flow, transported density and rate remain unchanged in the conclusions. -/
theorem moment_transport_local {P : E × Plane → ℝ} {K S : Set (E × Plane)}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hP : ContDiffOn ℝ 1 P S)
    {a : ℝ → E} (ha : AbsolutelyContinuousOnInterval a 0 1)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransport μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    (hTube : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      μ t x ≠ 0 → (a t, x) ∈ K) :
    Integrable (fun x : Plane => μ₀ x * P (a 0, x)) volume ∧
      Integrable (fun p : ℝ × Plane => μ p.1 p.2 * fderiv ℝ P (a p.1, p.2) (deriv a p.1, 0))
        (timeMeasure.prod (volume : Measure Plane)) ∧
      Integrable (fun p : ℝ × Plane => μ p.1 p.2 * fderiv ℝ P (a p.1, p.2) (0, u p.1 p.2))
        (timeMeasure.prod (volume : Measure Plane)) ∧
      Integrable (rate P a μ u) timeMeasure ∧
      AbsolutelyContinuousOnInterval (moment P a μ) 0 1 ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
        HasDerivAt (moment P a μ) (rate P a μ u t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x : Plane => μ t x * P (a t, x)) volume ∧
        moment P a μ t = (∫ x : Plane, μ₀ x * P (a 0, x)) + ∫ s in 0..t, rate P a μ u s := by
  obtain ⟨Pe, hPe, hval, hjet⟩ := exists_extension hK hS hKS hP
  have hm := ParameterScalarTransport.moment_transport hPe ha hflow htransport hμ₀ hc hμ hu hU hspeed
  have ht := hm.1.congr (weighted_fderiv_congr ha hK hμ hTube hjet (fun p => (deriv a p.1, 0)))
  have hx := hm.2.1.congr (weighted_fderiv_congr ha hK hμ hTube hjet (fun p => (0, u p.1 p.2)))
  have hrat (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : rate Pe a μ u t = rate P a μ u t :=
    rate_eq_of_jets hjet (hTube t ht)
  have hrAE : rate Pe a μ u =ᵐ[timeMeasure] rate P a μ u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hrat t ht
  have hr : Integrable (rate P a μ u) timeMeasure := hm.2.2.1.congr hrAE
  have hv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (fun x : Plane => μ t x * Pe (a t, x)) =ᵐ[volume] fun x => μ t x * P (a t, x) := by
    filter_upwards [hTube t ht] with x hxt
    by_cases hz : μ t x = 0
    · simp only [hz, zero_mul]
    · rw [hval (hxt hz)]
  have hzero : μ 0 =ᵐ[volume] μ₀ := by
    filter_upwards [hflow.trajectories, htransport 0 (by simp)] with x hx hh
    rwa [hx.2.1] at hh
  have hinit : (fun x : Plane => μ₀ x * Pe (a 0, x)) =ᵐ[volume] fun x => μ₀ x * P (a 0, x) := by
    filter_upwards [hv 0 (by simp), hzero] with x hx hz
    simpa only [hz] using hx
  have hi0 : Integrable (fun x : Plane => μ₀ x * Pe (a 0, x)) volume :=
    (hm.2.2.2.2.2 0 (by simp)).1.congr (hzero.mono fun x hx => by simp only [hx])
  have hFTC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : moment P a μ t =
      (∫ x : Plane, μ₀ x * P (a 0, x)) + ∫ s in 0..t, rate P a μ u s := by
    rw [← moment_eq_of_values hval (hTube t ht), (hm.2.2.2.2.2 t ht).2,
      integral_congr_ae hinit]
    congr 1
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hrAE.filter_mono (ae_mono (Measure.restrict_mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl)))
  obtain ⟨hac, hd⟩ := regularity_of_integral_equation hr hFTC
  exact ⟨hi0.congr hinit, ht, hx, hr, hac, hd, fun t ht =>
    ⟨(hm.2.2.2.2.2 t ht).1.congr (hv t ht), hFTC t ht⟩⟩

end EulerLean.Patch.LocalParameterScalarTransport
