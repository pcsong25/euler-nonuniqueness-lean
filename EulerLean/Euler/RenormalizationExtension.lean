import EulerLean.Euler.FlowWeakTransport
import EulerLean.Euler.Incompressibility
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Constant offsets in initial-boundary renormalized transport

Source: the renormalized identities and truncation discussion in Lemma 6.5,
PDF p. 67, arXiv:2610.40553v1. Constant offsets are handled through actual weak
incompressibility; they are not assumed globally integrable on the whole plane.

The constant-density identity is proved from real-time FTC, weak incompressibility,
and justified Fubini. Open-slab local integrability is supplemented by the genuine
bounded-speed estimate when proving integrability at the temporal endpoints.
The canonical construction exponent `q > 2` supplies this estimate from initial
`L¹ ∩ L^q`; the evolution's declared `p > 1` is unchanged.

The bounded `C¹`, compact-derivative class without `B(0)=0` is proved equivalent
to the normalized source class. A more general continuous composition is covered
when its centered initial composition is actually integrable. No unrestricted
superlinear-growth renormalization or Euler/flow existence theorem is asserted.
-/

namespace EulerLean.Euler

open MeasureTheory Measure Set
open scoped ENNReal NNReal Topology

/-- A smooth compact time factor supported in the interior turns an initial test
into a genuine interior spacetime test. -/
theorem IsInitialTransportTest.interior_time_mul
    {ψ : ℝ × ℂ → ℝ} (hψ : IsInitialTransportTest ψ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hsupport : tsupport g ⊆ Ioo (0 : ℝ) 1) :
    WeakEquation.IsInteriorTest (fun z : ℝ × ℂ ↦ g z.1 * ψ z) := by
  refine ⟨(hg.comp contDiff_fst).mul hψ.smooth, hψ.compactSupport.mul_left, ?_⟩
  intro z hz
  have hgcomp : z ∈ tsupport (fun z : ℝ × ℂ ↦ g z.1) := tsupport_mul_subset_left hz
  have ht : z.1 ∈ tsupport g := tsupport_comp_subset_preimage g continuous_fst hgcomp
  exact ⟨hsupport ht, mem_univ _⟩

/-- Multiplication by a time factor does not differentiate that factor in the
actual spatial transport direction `(0,u)`. -/
theorem divergenceDensity_time_mul {ψ : ℝ × ℂ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (u : ℝ → ℂ → ℂ) (z : ℝ × ℂ) :
    WeakEquation.divergenceDensity u (fun p : ℝ × ℂ ↦ g p.1 * ψ p) z =
      g z.1 * WeakEquation.divergenceDensity u ψ z := by
  have hgderiv := ((hg.differentiable (by simp)) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have hgdiff : DifferentiableAt ℝ (fun p : ℝ × ℂ ↦ g p.1) z := hgderiv.differentiableAt
  have hgf : fderiv ℝ (fun p : ℝ × ℂ ↦ g p.1) z =
      (fderiv ℝ g z.1).comp (ContinuousLinearMap.fst ℝ ℝ ℂ) := by
    simpa only [Function.comp_def] using hgderiv.fderiv
  unfold WeakEquation.divergenceDensity
  rw [fderiv_fun_mul hgdiff ((hψ.differentiable (by simp)) z), hgf]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  change g z.1 * (fderiv ℝ ψ z) (0, u z.1 z.2) + ψ z * (fderiv ℝ g z.1) 0 = _
  rw [map_zero, mul_zero, add_zero]

/-- Weak incompressibility extends to a test reaching the temporal boundary
provided its actual divergence density is integrable. The proof uses time tests
and the distributional fundamental lemma, with justified Fubini. -/
theorem divergenceDensity_integral_eq_zero_of_initialTest
    {u : ℝ → ℂ → ℂ} (hdiv : WeakEquation.IsWeaklyDivergenceFree u)
    {ψ : ℝ × ℂ → ℝ} (hψ : IsInitialTransportTest ψ)
    (hint : Integrable (WeakEquation.divergenceDensity u ψ) WeakEquation.spacetimeVolume) :
    (∫ z, WeakEquation.divergenceDensity u ψ z ∂WeakEquation.spacetimeVolume) = 0 := by
  have hprod : Integrable (WeakEquation.divergenceDensity u ψ)
      (((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).prod (volume : Measure ℂ)) := by
    simpa only [Flow.spacetimeVolume_eq_restrictedTime_prod] using hint
  let f : ℝ → ℝ := fun t ↦ ∫ x : ℂ, WeakEquation.divergenceDensity u ψ (t, x)
  have hf : IntegrableOn f (Ioo (0 : ℝ) 1) volume := hprod.integral_prod_left
  have hzero : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo (0 : ℝ) 1 → f t = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrableOn
    intro g hg hc hgsupport
    have htest := hψ.interior_time_mul hg hgsupport
    have hweighted : Integrable (fun z : ℝ × ℂ ↦ g z.1 * WeakEquation.divergenceDensity u ψ z)
        WeakEquation.spacetimeVolume := by
      apply (hdiv.tested_integrable _ htest).congr
      exact Filter.Eventually.of_forall fun z ↦ divergenceDensity_time_mul hψ.smooth hg u z
    have hweighted_prod : Integrable
        (fun z : ℝ × ℂ ↦ g z.1 * WeakEquation.divergenceDensity u ψ z)
        (((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).prod (volume : Measure ℂ)) := by
      simpa only [Flow.spacetimeVolume_eq_restrictedTime_prod] using hweighted
    have hz : ∀ t : ℝ, t ∉ Ioo (0 : ℝ) 1 → g t * f t = 0 := by
      intro t ht
      have ht' : t ∉ tsupport g := fun h ↦ ht (hgsupport h)
      rw [image_eq_zero_of_notMem_tsupport ht', zero_mul]
    change (∫ t : ℝ, g t * f t) = 0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    calc
      _ = ∫ z, g z.1 * WeakEquation.divergenceDensity u ψ z ∂WeakEquation.spacetimeVolume := by
        rw [Flow.spacetimeVolume_eq_restrictedTime_prod, integral_prod _ hweighted_prod]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t ↦ (integral_const_mul (g t) _).symm
      _ = ∫ z, WeakEquation.divergenceDensity u (fun p : ℝ × ℂ ↦ g p.1 * ψ p) z
          ∂WeakEquation.spacetimeVolume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z ↦ (divergenceDensity_time_mul hψ.smooth hg u z).symm
      _ = 0 := hdiv.divergence_eq _ htest
  rw [Flow.spacetimeVolume_eq_restrictedTime_prod, integral_prod _ hprod]
  apply integral_eq_zero_of_ae
  exact (ae_restrict_iff' measurableSet_Ioo).mpr hzero

/-- The actual derivative field of a compact smooth test is globally integrable. -/
theorem IsInitialTransportTest.fderiv_integrable
    {ψ : ℝ × ℂ → ℝ} (hψ : IsInitialTransportTest ψ) :
    Integrable (fderiv ℝ ψ) (volume : Measure (ℝ × ℂ)) :=
  (hψ.smooth.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
    (hψ.compactSupport.fderiv ℝ)

/-- The time derivative is absolutely integrable on the entire physical slab,
including neighborhoods of its temporal endpoints. -/
theorem IsInitialTransportTest.timeDerivative_integrable
    {ψ : ℝ × ℂ → ℝ} (hψ : IsInitialTransportTest ψ) :
    Integrable (fun z : ℝ × ℂ ↦ fderiv ℝ ψ z (1, 0)) WeakEquation.spacetimeVolume := by
  have hcont : Continuous (fun z : ℝ × ℂ ↦ fderiv ℝ ψ z (1, 0)) :=
    (hψ.smooth.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
  have hint : Integrable (fun z : ℝ × ℂ ↦ fderiv ℝ ψ z (1, 0)) volume := by
    apply hψ.fderiv_integrable.norm.mono' hcont.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z ↦ by
      simpa only [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, mul_one] using
        (fderiv ℝ ψ z).le_opNorm ((1 : ℝ), (0 : ℂ))
  exact hint.mono_measure Measure.restrict_le_self

/-- Actual bounded speed supplies the endpoint integrability that open-slab
local integrability alone does not imply. -/
theorem IsInitialTransportTest.divergenceDensity_integrable_of_bound
    {ψ : ℝ × ℂ → ℝ} (hψ : IsInitialTransportTest ψ) {u : ℝ → ℂ → ℂ}
    (hu : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ u z.1 z.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hspeed : ∀ᵐ z ∂WeakEquation.spacetimeVolume, ‖u z.1 z.2‖ ≤ U) :
    Integrable (WeakEquation.divergenceDensity u ψ) WeakEquation.spacetimeVolume := by
  have hDf : Integrable (fderiv ℝ ψ) WeakEquation.spacetimeVolume :=
    hψ.fderiv_integrable.mono_measure Measure.restrict_le_self
  have hmeas : AEStronglyMeasurable (WeakEquation.divergenceDensity u ψ)
      WeakEquation.spacetimeVolume :=
    (hψ.smooth.continuous_fderiv_apply (by simp)).comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk (aestronglyMeasurable_const.prodMk hu))
  apply (hDf.norm.const_mul U).mono' hmeas
  filter_upwards [hspeed] with z hz
  calc
    _ ≤ ‖fderiv ℝ ψ z‖ * ‖((0 : ℝ), u z.1 z.2)‖ := (fderiv ℝ ψ z).le_opNorm _
    _ = ‖fderiv ℝ ψ z‖ * ‖u z.1 z.2‖ := by
      simp only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    _ ≤ ‖fderiv ℝ ψ z‖ * U := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    _ = U * ‖fderiv ℝ ψ z‖ := mul_comm _ _

/-- Real-time FTC and justified Fubini produce the initial boundary term for
the constant density, without assuming that density belongs to global `L¹`. -/
theorem IsInitialTransportTest.timeDerivative_integral_eq
    {ψ : ℝ × ℂ → ℝ} (hψ : IsInitialTransportTest ψ) :
    (∫ z, fderiv ℝ ψ z (1, 0) ∂WeakEquation.spacetimeVolume) =
      -(∫ x : ℂ, ψ (0, x)) := by
  have hprod : Integrable (fun z : ℝ × ℂ ↦ fderiv ℝ ψ z (1, 0))
      (((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).prod (volume : Measure ℂ)) := by
    simpa only [Flow.spacetimeVolume_eq_restrictedTime_prod] using hψ.timeDerivative_integrable
  rw [Flow.spacetimeVolume_eq_restrictedTime_prod, integral_prod_symm _ hprod]
  calc
    _ = ∫ x : ℂ, -ψ (0, x) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ by
        have hderiv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ ψ (s, x))
            (fderiv ℝ ψ (t, x) (1, 0)) t := by
          have h := ((hψ.smooth.differentiable (by simp)) (t, x)).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
          simpa only [Function.comp_def, id_eq] using h
        have hcont : Continuous (fun t : ℝ ↦ fderiv ℝ ψ (t, x) (1, 0)) :=
          ((hψ.smooth.continuous_fderiv_apply (by simp)).comp
            (continuous_id.prodMk continuous_const)).comp (continuous_id.prodMk continuous_const)
        calc
          _ = ∫ t in (0 : ℝ)..1, fderiv ℝ ψ (t, x) (1, 0) := by
            rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
          _ = ψ (1, x) - ψ (0, x) := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ ↦ hderiv t) (hcont.intervalIntegrable _ _)
          _ = _ := by rw [hψ.terminal_zero, zero_sub]
    _ = _ := integral_neg _

/-- A compact initial-boundary test remains spatially integrable at time zero. -/
theorem IsInitialTransportTest.initial_slice_integrable
    {ψ : ℝ × ℂ → ℝ} (hψ : IsInitialTransportTest ψ) :
    Integrable (fun x : ℂ ↦ ψ (0, x)) volume :=
  (hψ.smooth.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (hasCompactSupport_spatialSlice hψ.compactSupport 0)

/-- The constant-one density solves the actual initial-boundary transport
equation under genuine incompressibility and actual bounded speed. -/
theorem hasWeakTransportWithInitial_one_of_divergenceFree
    {u : ℝ → ℂ → ℂ} (hdiv : WeakEquation.IsWeaklyDivergenceFree u)
    (hu : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ u z.1 z.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hspeed : ∀ᵐ z ∂WeakEquation.spacetimeVolume, ‖u z.1 z.2‖ ≤ U) :
    HasWeakTransportWithInitial (fun _ _ ↦ 1) (fun _ ↦ 1) u := by
  intro ψ hψ
  have hT := hψ.timeDerivative_integrable
  have hS := hψ.divergenceDensity_integrable_of_bound hu hspeed
  refine ⟨?_, ?_, ?_⟩
  · have hsum : transportDensity (fun _ _ ↦ 1) u ψ =
        (fun z : ℝ × ℂ ↦ fderiv ℝ ψ z (1, 0)) + WeakEquation.divergenceDensity u ψ := by
      funext z
      simp only [transportDensity, one_mul, Pi.add_apply, WeakEquation.divergenceDensity]
    rw [hsum]
    exact hT.add hS
  · simpa only [one_mul] using hψ.initial_slice_integrable
  · have heq : (∫ z, fderiv ℝ ψ z (1, 0) + WeakEquation.divergenceDensity u ψ z
          ∂WeakEquation.spacetimeVolume) + (∫ x : ℂ, ψ (0, x)) = 0 := by
      rw [integral_add hT hS, hψ.timeDerivative_integral_eq,
        divergenceDensity_integral_eq_zero_of_initialTest hdiv hψ hS, add_zero, neg_add_cancel]
    simpa only [transportDensity, one_mul, WeakEquation.divergenceDensity] using heq

/-- The initial-boundary transport equation is linear in the transported quantity,
including the actual tested integrability requirements. -/
theorem HasWeakTransportWithInitial.add
    {a b : ℝ → ℂ → ℝ} {a₀ b₀ : ℂ → ℝ} {u : ℝ → ℂ → ℂ}
    (ha : HasWeakTransportWithInitial a a₀ u) (hb : HasWeakTransportWithInitial b b₀ u) :
    HasWeakTransportWithInitial (fun t x ↦ a t x + b t x) (fun x ↦ a₀ x + b₀ x) u := by
  intro ψ hψ
  obtain ⟨haT, ha₀T, hae⟩ := ha ψ hψ
  obtain ⟨hbT, hb₀T, hbe⟩ := hb ψ hψ
  have hd : transportDensity (fun t x ↦ a t x + b t x) u ψ =
      fun z ↦ transportDensity a u ψ z + transportDensity b u ψ z := by
    funext z
    unfold transportDensity
    ring
  have hi : (fun x : ℂ ↦ (a₀ x + b₀ x) * ψ (0, x)) =
      fun x ↦ a₀ x * ψ (0, x) + b₀ x * ψ (0, x) := by
    funext x
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hd]
    exact haT.add hbT
  · rw [hi]
    exact ha₀T.add hb₀T
  · rw [hd, hi, integral_add haT hbT, integral_add ha₀T hb₀T]
    linarith

/-- Scalar multiplication also preserves both tested integrals and the equation. -/
theorem HasWeakTransportWithInitial.const_mul
    {a : ℝ → ℂ → ℝ} {a₀ : ℂ → ℝ} {u : ℝ → ℂ → ℂ}
    (ha : HasWeakTransportWithInitial a a₀ u) (c : ℝ) :
    HasWeakTransportWithInitial (fun t x ↦ c * a t x) (fun x ↦ c * a₀ x) u := by
  intro ψ hψ
  obtain ⟨haT, ha₀T, hae⟩ := ha ψ hψ
  have hd : transportDensity (fun t x ↦ c * a t x) u ψ =
      fun z ↦ c * transportDensity a u ψ z := by
    funext z
    unfold transportDensity
    ring
  have hi : (fun x : ℂ ↦ (c * a₀ x) * ψ (0, x)) =
      fun x ↦ c * (a₀ x * ψ (0, x)) := by
    funext x
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hd]
    exact haT.const_mul c
  · rw [hi]
    exact ha₀T.const_mul c
  · rw [hd, hi, integral_const_mul, integral_const_mul, ← mul_add, hae, mul_zero]

/-- Subtracting the actual value at zero puts any bounded `C¹` function with
compactly supported derivative into the manuscript's normalized source class. -/
theorem isRenormalization_sub_value_zero {B : ℝ → ℝ}
    (hC1 : ContDiff ℝ 1 B) (hbounded : ∃ C : ℝ, ∀ a : ℝ, |B a| ≤ C)
    (hderiv : HasCompactSupport (deriv B)) :
    IsRenormalization (fun a ↦ B a - B 0) := by
  refine ⟨hC1.sub contDiff_const, ?_, by simp, ?_⟩
  · obtain ⟨C, hC⟩ := hbounded
    refine ⟨C + |B 0|, fun a ↦ ?_⟩
    have hsub : |B a - B 0| ≤ |B a| + |B 0| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (B a) (B 0)
    exact hsub.trans (add_le_add (hC a) le_rfl)
  · simpa only [deriv_sub_const_fun] using hderiv

/-- The bounded `C¹`, compact-derivative renormalization class without a
normalization at zero. Only tested integrability is required, so a constant offset
is not erroneously required to belong to whole-plane `L¹`. -/
def HasBoundedRenormalizedTransport (a : ℝ → ℂ → ℝ) (a₀ : ℂ → ℝ)
    (u : ℝ → ℂ → ℂ) : Prop :=
  ∀ B : ℝ → ℝ, ContDiff ℝ 1 B → (∃ C : ℝ, ∀ r : ℝ, |B r| ≤ C) →
    HasCompactSupport (deriv B) →
      HasWeakTransportWithInitial (fun t x ↦ B (a t x)) (fun x ↦ B (a₀ x)) u

/-- Once the constant-one equation is proved, zero normalization is equivalent
to the full bounded `C¹`, compact-derivative class. The reverse implication
adds the actual constant boundary equation and its integrability certificates. -/
theorem hasBoundedRenormalizedTransport_iff_of_constant
    {a : ℝ → ℂ → ℝ} {a₀ : ℂ → ℝ} {u : ℝ → ℂ → ℂ}
    (hconstant : HasWeakTransportWithInitial (fun _ _ ↦ 1) (fun _ ↦ 1) u) :
    HasBoundedRenormalizedTransport a a₀ u ↔ HasRenormalizedTransport a a₀ u := by
  constructor
  · intro h B hB
    exact h B hB.c1 hB.bounded hB.compactDerivative
  · intro h B hC1 hbounded hderiv
    have hnormalized := h (fun r ↦ B r - B 0)
      (isRenormalization_sub_value_zero hC1 hbounded hderiv)
    have hsum := hnormalized.add (hconstant.const_mul (B 0))
    have hv : (fun t x ↦ (B (a t x) - B 0) + B 0 * 1) = (fun t x ↦ B (a t x)) := by
      funext t x
      ring
    have hi : (fun x ↦ (B (a₀ x) - B 0) + B 0 * 1) = (fun x ↦ B (a₀ x)) := by
      funext x
      ring
    change HasWeakTransportWithInitial (fun t x ↦ (B (a t x) - B 0) + B 0 * 1)
      (fun x ↦ (B (a₀ x) - B 0) + B 0 * 1) u at hsum
    rwa [hv, hi] at hsum

/-- Under genuine incompressibility and bounded speed, the normalized p.67 class
is equivalent to its bounded constant-offset extension. -/
theorem hasBoundedRenormalizedTransport_iff_of_divergenceFree
    {a : ℝ → ℂ → ℝ} {a₀ : ℂ → ℝ} {u : ℝ → ℂ → ℂ}
    (hdiv : WeakEquation.IsWeaklyDivergenceFree u)
    (hu : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ u z.1 z.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hspeed : ∀ᵐ z ∂WeakEquation.spacetimeVolume, ‖u z.1 z.2‖ ≤ U) :
    HasBoundedRenormalizedTransport a a₀ u ↔ HasRenormalizedTransport a a₀ u :=
  hasBoundedRenormalizedTransport_iff_of_constant
    (hasWeakTransportWithInitial_one_of_divergenceFree hdiv hu hspeed)

/-- The actual RLF, exact transport, and bounded divergence-free velocity imply
the full bounded constant-offset class, without globally integrating `B(a₀)`. -/
theorem hasBoundedRenormalizedTransport_of_flow
    {u X Y : ℝ → ℂ → ℂ} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → ℂ → ℝ} {a₀ : ℂ → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ a z.1 z.2) WeakEquation.spacetimeVolume)
    (ha₀ : Integrable a₀ volume) (hdiv : WeakEquation.IsWeaklyDivergenceFree u)
    (hu : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ u z.1 z.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ᵐ z ∂WeakEquation.spacetimeVolume, ‖u z.1 z.2‖ ≤ U) :
    HasBoundedRenormalizedTransport a a₀ u :=
  (hasBoundedRenormalizedTransport_iff_of_divergenceFree hdiv hu hspeed).mpr
    (hasRenormalizedTransport_of_flow hflow htransport ha ha₀ hu hU hspeed)

/-- The same constant-offset argument applies beyond the bounded source class
whenever the *centered* initial composition is actually integrable. This includes
no assumption that a nonzero constant offset belongs to whole-plane `L¹`. -/
theorem hasWeakTransportWithInitial_continuous_centered_of_flow
    {u X Y : ℝ → ℂ → ℂ} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → ℂ → ℝ} {a₀ : ℂ → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ a z.1 z.2) WeakEquation.spacetimeVolume)
    (hdiv : WeakEquation.IsWeaklyDivergenceFree u)
    (hu : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ u z.1 z.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ᵐ z ∂WeakEquation.spacetimeVolume, ‖u z.1 z.2‖ ≤ U)
    {B : ℝ → ℝ} (hB : Continuous B)
    (hB₀ : Integrable (fun x : ℂ ↦ B (a₀ x) - B 0) volume) :
    HasWeakTransportWithInitial (fun t x ↦ B (a t x)) (fun x ↦ B (a₀ x)) u := by
  have hnormalized := hasWeakTransportWithInitial_comp_of_flow hflow htransport ha
    (hB.sub continuous_const) hB₀ hu hU hspeed
  have hconstant := hasWeakTransportWithInitial_one_of_divergenceFree hdiv hu hspeed
  have hsum := hnormalized.add (hconstant.const_mul (B 0))
  have hv : (fun t x ↦ (B (a t x) - B 0) + B 0 * 1) = (fun t x ↦ B (a t x)) := by
    funext t x
    ring
  have hi : (fun x ↦ (B (a₀ x) - B 0) + B 0 * 1) = (fun x ↦ B (a₀ x)) := by
    funext x
    ring
  change HasWeakTransportWithInitial (fun t x ↦ (B (a t x) - B 0) + B 0 * 1)
    (fun x ↦ (B (a₀ x) - B 0) + B 0 * 1) u at hsum
  rwa [hv, hi] at hsum

/-- The canonical `L¹ ∩ L^q` construction, `q > 2`, proves the speed bound used
in the bounded constant-offset extension; no extra speed oracle is assumed. -/
theorem hasBoundedRenormalizedTransport_of_canonical_flow
    {q : ℝ} (hq : 2 < q) {u X Y : ℝ → ℂ → ℂ}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → ℂ → ℝ} {ω₀ : ℂ → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (hcanonical : IsCanonicalVelocity ω u) (hdiv : WeakEquation.IsWeaklyDivergenceFree u)
    (hω : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ ω z.1 z.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ u z.1 z.2) WeakEquation.spacetimeVolume)
    (hω₀1 : MemLp ω₀ 1 volume) (hω₀q : MemLp ω₀ (ENNReal.ofReal q) volume) :
    HasBoundedRenormalizedTransport ω ω₀ u := by
  obtain ⟨U, hU, hspeed⟩ := canonical_spacetime_speed_bound_of_flow hq hflow htransport
    hcanonical hu hω₀1 hω₀q
  exact hasBoundedRenormalizedTransport_of_flow hflow htransport hω
    (memLp_one_iff_integrable.mp hω₀1) hdiv hu hU hspeed

/-- The bounded constant-offset renormalizations hold for an actual evolution
with its construction-datum exponent `q > 2`, preserving its declared `p > 1`. -/
theorem LagrangianEulerEvolution.bounded_renormalized_transport
    {p : ℝ} {hp : 1 < p} {ω₀ : ℂ → ℝ} (e : LagrangianEulerEvolution p hp ω₀)
    {q : ℝ} (hq : 2 < q) (hω₀q : MemLp ω₀ (ENNReal.ofReal q) volume) :
    HasBoundedRenormalizedTransport e.vorticity ω₀ e.velocity := by
  have hω₀1 : MemLp ω₀ 1 volume :=
    (memLp_congr_ae e.initialVorticity).mp (e.vorticity_l1.memLp 0 ⟨le_rfl, zero_le_one⟩)
  exact hasBoundedRenormalizedTransport_of_canonical_flow hq e.regularLagrangianFlow
    e.exactTransport e.canonical e.weakEuler.2 e.vorticity_measurable e.velocity_measurable hω₀1 hω₀q

end EulerLean.Euler
