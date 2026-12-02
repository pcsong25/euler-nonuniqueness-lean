import EulerLean.Euler.WeakEquation
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
# Integrability of compactly tested Euler densities

Source: the distributional momentum and divergence equations in Theorem 1.2,
PDF p. 3, and the local estimates of Section 6.1, pp. 64–65.
These lemmas derive tested integrability from genuine local integrability and
smooth compact tests inside the physical slab; no equation or existence is assumed.
-/

namespace EulerLean.WeakEquation

open MeasureTheory Set

/-- A fixed directional derivative of a smooth interior test is continuous. -/
theorem IsInteriorTest.continuous_directionalDerivative
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ × ℂ → F} (hφ : IsInteriorTest φ) (v : ℝ × ℂ) :
    Continuous (fun z => fderiv ℝ φ z v) :=
  (hφ.smooth.continuous_fderiv_apply (by simp)).comp
    (continuous_id.prodMk continuous_const)

/-- The derivative of a compact smooth test has a global finite operator bound. -/
theorem IsInteriorTest.exists_fderiv_bound
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ × ℂ → F} (hφ : IsInteriorTest φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖fderiv ℝ φ z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hφ.compactSupport.fderiv ℝ).exists_bound_of_continuous
    (hφ.smooth.continuous_fderiv (by simp))
  exact ⟨C, (norm_nonneg _).trans (hC (0, 0)), hC⟩

/-- Fixed and variable directional derivatives vanish off the support of the test. -/
theorem fderiv_apply_eq_zero_off_tsupport
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ × ℂ → F} {z : ℝ × ℂ} (hz : z ∉ tsupport φ) (v : ℝ × ℂ) :
    fderiv ℝ φ z v = 0 := by
  rw [fderiv_of_notMem_tsupport ℝ hz]
  rfl

/-- A density integrable on a compact test support, and zero off that support,
is integrable on the physical slab. -/
theorem integrable_spacetime_of_integrableOn_support
    {F : Type*} [NormedAddCommGroup F] {f : ℝ × ℂ → F} {K : Set (ℝ × ℂ)}
    (hf : IntegrableOn f K volume) (hzero : ∀ z ∉ K, f z = 0) :
    Integrable f spacetimeVolume := by
  exact (hf.integrable_of_forall_notMem_eq_zero hzero).mono_measure
    Measure.restrict_le_self

/-- Local velocity integrability suffices for every compact interior divergence test. -/
theorem divergenceDensity_integrable
    {u : ℝ → ℂ → ℂ}
    (hu : LocallyIntegrableOn (fun z : ℝ × ℂ => u z.1 z.2) spacetimeSlab)
    {ψ : ℝ × ℂ → ℝ} (hψ : IsInteriorTest ψ) :
    Integrable (divergenceDensity u ψ) spacetimeVolume := by
  have huK := hu.integrableOn_compact_subset hψ.support_subset hψ.compactSupport
  obtain ⟨C, hC0, hC⟩ := hψ.exists_fderiv_bound
  have heval := hψ.smooth.continuous_fderiv_apply (by simp)
  have hdir : AEStronglyMeasurable (fun z : ℝ × ℂ => ((0 : ℝ), u z.1 z.2))
      ((volume : Measure (ℝ × ℂ)).restrict (tsupport ψ)) :=
    aestronglyMeasurable_const.prodMk huK.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (divergenceDensity u ψ)
      ((volume : Measure (ℝ × ℂ)).restrict (tsupport ψ)) :=
    heval.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hdir)
  have hbound : ∀ z : ℝ × ℂ, ‖divergenceDensity u ψ z‖ ≤ C * ‖u z.1 z.2‖ := by
    intro z
    calc
      ‖divergenceDensity u ψ z‖ ≤ ‖fderiv ℝ ψ z‖ * ‖((0 : ℝ), u z.1 z.2)‖ :=
        (fderiv ℝ ψ z).le_opNorm _
      _ ≤ C * ‖u z.1 z.2‖ := by
        simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] using
          mul_le_mul_of_nonneg_right (hC z) (norm_nonneg (u z.1 z.2))
  have hK : IntegrableOn (divergenceDensity u ψ) (tsupport ψ) volume :=
    (huK.norm.const_mul C).mono hmeas
      (Filter.Eventually.of_forall fun z => (hbound z).trans (le_abs_self _))
  apply integrable_spacetime_of_integrableOn_support hK
  intro z hz
  exact fderiv_apply_eq_zero_off_tsupport hz _

/-- Local integrability of `u`, `‖u‖²`, and `P` makes every compact interior
momentum test integrable. Thus tested integrability adds no PDE hypothesis. -/
theorem momentumDensity_integrable
    {u : ℝ → ℂ → ℂ} {P : ℝ → ℂ → ℝ}
    (hlocal : LocalEulerIntegrability u P)
    {φ : ℝ × ℂ → ℂ} (hφ : IsInteriorTest φ) :
    Integrable (momentumDensity u P φ) spacetimeVolume := by
  let ν : Measure (ℝ × ℂ) := volume.restrict (tsupport φ)
  have huK : Integrable (fun z : ℝ × ℂ => u z.1 z.2) ν :=
    hlocal.velocity.integrableOn_compact_subset hφ.support_subset hφ.compactSupport
  have hu₂K : Integrable (fun z : ℝ × ℂ => ‖u z.1 z.2‖ ^ 2) ν :=
    hlocal.velocity_sq.integrableOn_compact_subset hφ.support_subset hφ.compactSupport
  have hPK : Integrable (fun z : ℝ × ℂ => P z.1 z.2) ν :=
    hlocal.pressure.integrableOn_compact_subset hφ.support_subset hφ.compactSupport
  obtain ⟨C, hC0, hC⟩ := hφ.exists_fderiv_bound
  have hDbound (z : ℝ × ℂ) (v : ℝ × ℂ) :
      ‖fderiv ℝ φ z v‖ ≤ C * ‖v‖ :=
    ((fderiv ℝ φ z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hC z) (norm_nonneg v))
  have htimebound (z : ℝ × ℂ) : ‖timeTestDerivative φ z‖ ≤ C := by
    simpa [timeTestDerivative, Prod.norm_def] using hDbound z (1, 0)
  have hspacebound (z : ℝ × ℂ) (v : ℂ) :
      ‖spatialTestDerivative φ z v‖ ≤ C * ‖v‖ := by
    simpa [spatialTestDerivative, Prod.norm_def] using hDbound z (0, v)
  have hdivbound (z : ℝ × ℂ) : |spatialTestDivergence φ z| ≤ 2 * C := by
    calc
      |spatialTestDivergence φ z| ≤
          |(spatialTestDerivative φ z 1).re| +
            |(spatialTestDerivative φ z Complex.I).im| := abs_add_le _ _
      _ ≤ ‖spatialTestDerivative φ z 1‖ +
          ‖spatialTestDerivative φ z Complex.I‖ :=
        add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
      _ ≤ C * ‖(1 : ℂ)‖ + C * ‖Complex.I‖ :=
        add_le_add (hspacebound z 1) (hspacebound z Complex.I)
      _ = 2 * C := by simp; ring
  have htimeMeas : AEStronglyMeasurable (timeTestDerivative φ) ν :=
    (hφ.continuous_directionalDerivative (1, 0)).aestronglyMeasurable
  have hdir : AEStronglyMeasurable (fun z : ℝ × ℂ => ((0 : ℝ), u z.1 z.2)) ν :=
    aestronglyMeasurable_const.prodMk huK.aestronglyMeasurable
  have hspaceMeas : AEStronglyMeasurable
      (fun z : ℝ × ℂ => spatialTestDerivative φ z (u z.1 z.2)) ν :=
    (hφ.smooth.continuous_fderiv_apply (by simp)).comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk hdir)
  have hdivCont : Continuous (spatialTestDivergence φ) :=
    (Complex.continuous_re.comp (hφ.continuous_directionalDerivative (0, 1))).add
      (Complex.continuous_im.comp (hφ.continuous_directionalDerivative (0, Complex.I)))
  have htime : Integrable
      (fun z : ℝ × ℂ => inner ℝ (u z.1 z.2) (timeTestDerivative φ z)) ν := by
    apply (huK.norm.const_mul C).mono (huK.aestronglyMeasurable.inner htimeMeas)
    exact Filter.Eventually.of_forall fun z => by
      calc
        ‖inner ℝ (u z.1 z.2) (timeTestDerivative φ z)‖ ≤
            ‖u z.1 z.2‖ * ‖timeTestDerivative φ z‖ := norm_inner_le_norm _ _
        _ ≤ ‖u z.1 z.2‖ * C :=
          mul_le_mul_of_nonneg_left (htimebound z) (norm_nonneg _)
        _ = C * ‖u z.1 z.2‖ := mul_comm _ _
        _ ≤ ‖C * ‖u z.1 z.2‖‖ := le_abs_self _
  have hconvection : Integrable
      (fun z : ℝ × ℂ => inner ℝ (u z.1 z.2)
        (spatialTestDerivative φ z (u z.1 z.2))) ν := by
    apply (hu₂K.const_mul C).mono (huK.aestronglyMeasurable.inner hspaceMeas)
    exact Filter.Eventually.of_forall fun z => by
      calc
        ‖inner ℝ (u z.1 z.2) (spatialTestDerivative φ z (u z.1 z.2))‖ ≤
            ‖u z.1 z.2‖ * ‖spatialTestDerivative φ z (u z.1 z.2)‖ :=
          norm_inner_le_norm _ _
        _ ≤ ‖u z.1 z.2‖ * (C * ‖u z.1 z.2‖) :=
          mul_le_mul_of_nonneg_left (hspacebound z (u z.1 z.2)) (norm_nonneg _)
        _ = C * ‖u z.1 z.2‖ ^ 2 := by ring
        _ ≤ ‖C * ‖u z.1 z.2‖ ^ 2‖ := le_abs_self _
  have hpressure : Integrable
      (fun z : ℝ × ℂ => P z.1 z.2 * spatialTestDivergence φ z) ν := by
    apply (hPK.norm.const_mul (2 * C)).mono
      (hPK.aestronglyMeasurable.mul hdivCont.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun z => by
      calc
        ‖P z.1 z.2 * spatialTestDivergence φ z‖ =
            ‖P z.1 z.2‖ * |spatialTestDivergence φ z| := norm_mul _ _
        _ ≤ ‖P z.1 z.2‖ * (2 * C) :=
          mul_le_mul_of_nonneg_left (hdivbound z) (norm_nonneg _)
        _ = (2 * C) * ‖P z.1 z.2‖ := mul_comm _ _
        _ ≤ ‖(2 * C) * ‖P z.1 z.2‖‖ := le_abs_self _
  have hK : IntegrableOn (momentumDensity u P φ) (tsupport φ) volume :=
    (htime.add hconvection).add hpressure
  apply integrable_spacetime_of_integrableOn_support hK
  intro z hz
  simp [momentumDensity, timeTestDerivative, spatialTestDerivative,
    spatialTestDivergence, fderiv_of_notMem_tsupport ℝ hz]

/-- The explicit tested-integrability field in the weak momentum interface is
redundant: local integrability and the distributional identities suffice. -/
theorem hasWeakEulerMomentum_iff_local_and_tests
    {u : ℝ → ℂ → ℂ} {P : ℝ → ℂ → ℝ} :
    HasWeakEulerMomentum u P ↔
      LocalEulerIntegrability u P ∧
        ∀ φ : ℝ × ℂ → ℂ, IsInteriorTest φ →
          (∫ z, momentumDensity u P φ z ∂spacetimeVolume) = 0 := by
  constructor
  · intro h
    exact ⟨h.locallyIntegrable, h.momentum_eq⟩
  · rintro ⟨hlocal, heq⟩
    exact ⟨hlocal, fun _ hφ => momentumDensity_integrable hlocal hφ, heq⟩

/-- The explicit tested-integrability field in the divergence interface follows
from local velocity integrability and the smooth compact test assumptions. -/
theorem isWeaklyDivergenceFree_iff_local_and_tests {u : ℝ → ℂ → ℂ} :
    IsWeaklyDivergenceFree u ↔
      LocallyIntegrableOn (fun z : ℝ × ℂ => u z.1 z.2) spacetimeSlab ∧
        ∀ ψ : ℝ × ℂ → ℝ, IsInteriorTest ψ →
          (∫ z, divergenceDensity u ψ z ∂spacetimeVolume) = 0 := by
  constructor
  · intro h
    exact ⟨h.locallyIntegrable, h.divergence_eq⟩
  · rintro ⟨hlocal, heq⟩
    exact ⟨hlocal, fun _ hψ => divergenceDensity_integrable hlocal hψ, heq⟩

end EulerLean.WeakEquation
