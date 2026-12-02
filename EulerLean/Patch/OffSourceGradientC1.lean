import EulerLean.Patch.OffSourceMaterialContinuity
import EulerLean.Euler.RegularFlowStrongTransport
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Actual C1 off-source kernel gradients from transport and rate continuity

Source PDF p.31. For the SAME original RLF and exact transported density,
existing strong-transport theorems derive every current L1 membership and
strong class continuity. A compact active off-pole tube, actual joint
velocity continuity and an observer C1 ONLY in the open time interval
then give genuine integrability and continuity of the original material
rate. No rate-continuity hypothesis is supplied.

The already proved EVERY-closed-time operator FTC is differentiated using
this actual continuous rate, after its genuine temporal integrability.
Consequently the original gradient integral, and the actual spatial
Frechet derivative of the canonical field along the observer, have the
claimed derivative at EVERY interior time and are genuinely C1 there.
No endpoint observer derivative, C1 velocity, higher time derivative,
joint C-infinity field, material budget or new evolution is assumed or
asserted. Actual bounded canonical velocity continuity is a separate
proved input available from strong transported vorticity classes.
-/

noncomputable section
namespace EulerLean.Patch.OffSourceGradientC1
open Set Filter MeasureTheory Euler OffSourceGradientOperatorTransport
open scoped Topology

theorem continuousOn_materialRate {T : ℝ}
    {K : Set (Plane × Plane)} (hK : IsCompact K) (hgap : K ⊆ OffSourceGradientTransport.offDiagonal)
    {a : ℝ → Plane} (ha : ContDiffOn ℝ 1 a (Ioo 0 T))
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htr : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : MemLp μ₀ 1 volume)
    (hu : ContinuousOn (Function.uncurry u) (Ioo (0 : ℝ) T ×ˢ univ))
    (hTube : ∀ t ∈ Ioo (0 : ℝ) T, ∀ᵐ y ∂(volume : Measure Plane), μ t y ≠ 0 → (a t,y) ∈ K) :
    (∀ t ∈ Ioo (0 : ℝ) T, Integrable (ExteriorMaterialRate.materialDensity (μ t) (a t) (deriv a t) (u t)) volume) ∧
      ContinuousOn (materialRate a μ u) (Ioo 0 T) := by
  have hm (t : Ioo (0 : ℝ) T) : MemLp (μ t) 1 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htr hμ₀ t
      ⟨t.property.1.le,t.property.2.le⟩).1
  have hmc : Continuous (fun t : Ioo (0 : ℝ) T => (hm t).toLp (μ t)) := by
    have hh := (Flow.RegularFlowStrongTransport.continuous_toLp_one hflow htr hμ₀).comp
      (show Continuous (fun t : Ioo (0 : ℝ) T => (⟨t,⟨t.property.1.le,t.property.2.le⟩⟩ : Icc (0 : ℝ) T)) from
        continuous_subtype_val.subtype_mk _)
    exact hh
  have hac : Continuous (fun t : Ioo (0 : ℝ) T => a t) :=
    continuousOn_iff_continuous_domRestrict.mp ha.continuousOn
  have hbc : Continuous (fun t : Ioo (0 : ℝ) T => deriv a t) :=
    continuousOn_iff_continuous_domRestrict.mp (ha.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl)
  have huc : Continuous (fun p : Ioo (0 : ℝ) T × Plane => u p.1 p.2) :=
    hu.comp_continuous (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd)
      (fun p => ⟨p.1.property,mem_univ _⟩)
  have hh := OffSourceMaterialContinuity.continuous_material_rate hK hgap
    (fun t : Ioo (0 : ℝ) T => μ t) hm hmc (fun t => a t) (fun t => deriv a t) hac hbc
    (fun t => u t) huc (fun t => hTube t t.property)
  exact ⟨fun t ht => hh.1 ⟨t,ht⟩,continuousOn_iff_continuous_domRestrict.mpr hh.2⟩

theorem gradient_c1 {T : ℝ} (hT : 0 < T)
    {K : Set (Plane × Plane)} (hK : IsCompact K) (hgap : K ⊆ OffSourceGradientTransport.offDiagonal)
    {a : ℝ → Plane} (ha : AbsolutelyContinuousOnInterval a 0 T) (haC1 : ContDiffOn ℝ 1 a (Ioo 0 T))
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htr : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) T ×ˢ univ))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : Plane, ‖u t y‖ ≤ U)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ y ∂(volume : Measure Plane), μ t y ≠ 0 → (a t,y) ∈ K) :
    ContinuousOn (materialRate a μ u) (Ioo 0 T) ∧
      (∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt (gradientMoment a μ) (materialRate a μ u t) t) ∧
      ContDiffOn ℝ 1 (gradientMoment a μ) (Ioo 0 T) ∧
      (∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt
        (fun s => fderiv ℝ (canonicalVelocity (μ s)) (a s)) (materialRate a μ u t) t) ∧
      ContDiffOn ℝ 1 (fun s => fderiv ℝ (canonicalVelocity (μ s)) (a s)) (Ioo 0 T) := by
  have huAE : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
    simpa only [← Measure.prod_restrict,Measure.restrict_univ] using
      hu.aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  have hFTC := operator_transport hT hK hgap ha hflow htr hμ₀ hc hμ huAE hU hspeed hTube
  have hRc := (continuousOn_materialRate hK hgap haC1 hflow htr (memLp_one_iff_integrable.mpr hμ₀)
    (hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
    (fun t ht => hTube t ⟨ht.1.le,ht.2.le⟩)).2
  have hD (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      HasDerivAt (gradientMoment a μ) (materialRate a μ u t) t := by
    have hiT : IntervalIntegrable (materialRate a μ u) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hFTC.2.2.1
    have hi : IntervalIntegrable (materialRate a μ u) volume 0 t :=
      hiT.mono_set (by
        rw [uIcc_of_le ht.1.le,uIcc_of_le hT.le]
        exact Icc_subset_Icc le_rfl ht.2.le)
    have hRI := intervalIntegral.integral_hasDerivAt_right hi
      (hRc.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hRc.continuousAt (isOpen_Ioo.mem_nhds ht))
    apply (hRI.const_add (gradientMoment a μ 0)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact hFTC.2.2.2.2.2 s hs
  have hGc : ContDiffOn ℝ 1 (gradientMoment a μ) (Ioo 0 T) :=
    (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr
      ⟨fun t ht => (hD t ht).differentiableAt.differentiableWithinAt,
        hRc.congr (fun t ht => (hD t ht).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffOn t ht))⟩
  obtain ⟨d,hd,hKd⟩ := OffSourceGradientOperatorRows.exists_uniform_gap hK hgap
  have he (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      gradientMoment a μ t=fderiv ℝ (canonicalVelocity (μ t)) (a t) :=
    gradientMoment_eq_fderiv (memLp_one_iff_integrable.mp
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htr
        (memLp_one_iff_integrable.mpr hμ₀) t ⟨ht.1.le,ht.2.le⟩).1) hd
      ((hTube t ⟨ht.1.le,ht.2.le⟩).mono fun y hy hn => hKd (a t,y) (hy hn))
  refine ⟨hRc,hD,hGc,?_,hGc.congr (fun t ht => (he t ht).symm)⟩
  intro t ht
  apply (hD t ht).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact (he s hs).symm

end EulerLean.Patch.OffSourceGradientC1
