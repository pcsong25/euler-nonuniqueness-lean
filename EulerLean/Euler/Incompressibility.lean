import EulerLean.Euler.CanonicalDivergence
import EulerLean.Euler.WeakIntegrability

/-!
# Canonical velocity implies the spacetime incompressibility condition

Source: (1.1), Definition 1.1, and Theorem 1.2, p. 3; Lemma 6.2, p. 64,
arXiv:2610.40553v1.

This closes the implication from the actual canonical velocity and `L¹` vorticity
slices to the weak spacetime divergence condition, under genuine local spacetime
velocity integrability. This local condition is already part of the weak momentum
interface. Slice compact support, the derivative restriction, tested integrability,
and Fubini are all proved. No `L³`, pointwise representative, or Euler existence
assertion is required.
-/

namespace EulerLean.Euler

open MeasureTheory Set

/-- A spatial slice of a genuinely compact spacetime test has compact support:
its support is contained in the projection of the original compact support. -/
theorem hasCompactSupport_spatialSlice {ψ : ℝ × Plane → ℝ}
    (hc : HasCompactSupport ψ) (t : ℝ) :
    HasCompactSupport (fun x : Plane ↦ ψ (t, x)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd)
  intro x hx
  exact ⟨(t, x), subset_tsupport ψ hx, rfl⟩

/-- The real smoothness of the fixed-time spatial slice. -/
theorem contDiff_spatialSlice {ψ : ℝ × Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Plane ↦ ψ (t, x)) :=
  hψ.comp (contDiff_const.prodMk contDiff_id)

/-- The spatial slice derivative is the full spacetime derivative on direction `(0,v)`. -/
theorem fderiv_spatialSlice {ψ : ℝ × Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (t : ℝ) (x v : Plane) :
    fderiv ℝ (fun x : Plane ↦ ψ (t, x)) x v = fderiv ℝ ψ (t, x) (0, v) := by
  have h := ((hψ.differentiable (by simp)) (t, x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)
  change (fderiv ℝ (ψ ∘ Prod.mk t) x) v = fderiv ℝ ψ (t, x) (0, v)
  rw [h.fderiv]
  rfl

/-- The canonical spatial identities integrate to the genuine spacetime divergence
identity, using the actual integrability of its compactly tested density. -/
theorem IsCanonicalVelocity.divergenceDensity_integral_eq_zero
    {ω : ℝ → Plane → ℝ} {u : ℝ → Plane → Plane} (hcanonical : IsCanonicalVelocity ω u)
    (hω : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) 1 volume)
    (hu : LocallyIntegrableOn (fun z : ℝ × Plane ↦ u z.1 z.2) WeakEquation.spacetimeSlab)
    {ψ : ℝ × Plane → ℝ} (hψ : WeakEquation.IsInteriorTest ψ) :
    (∫ z, WeakEquation.divergenceDensity u ψ z ∂WeakEquation.spacetimeVolume) = 0 := by
  have hint := WeakEquation.divergenceDensity_integrable hu hψ
  have hprod : IntegrableOn (WeakEquation.divergenceDensity u ψ)
      (Ioo (0 : ℝ) 1 ×ˢ (univ : Set Plane))
      ((volume : Measure ℝ).prod (volume : Measure Plane)) := by
    simpa only [WeakEquation.spacetimeVolume, WeakEquation.spacetimeSlab,
      Measure.volume_eq_prod, IntegrableOn] using hint
  change (∫ z in WeakEquation.spacetimeSlab,
    WeakEquation.divergenceDensity u ψ z ∂(volume : Measure (ℝ × Plane))) = 0
  rw [WeakEquation.spacetimeSlab, Measure.volume_eq_prod, setIntegral_prod _ hprod]
  simp only [setIntegral_univ]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  change (∫ x : Plane, WeakEquation.divergenceDensity u ψ (t, x)) = 0
  have hslice := hcanonical.spatial_distributionally_divergenceFree hω t
    (Ioo_subset_Icc_self ht) (contDiff_spatialSlice hψ.smooth t)
    (hasCompactSupport_spatialSlice hψ.compactSupport t)
  calc
    (∫ x : Plane, WeakEquation.divergenceDensity u ψ (t, x)) =
        ∫ x : Plane, fderiv ℝ (fun x : Plane ↦ ψ (t, x)) x (u t x) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ (fderiv_spatialSlice hψ.smooth t x (u t x)).symm
    _ = 0 := hslice.2

/-- The full weak-divergence interface follows from canonical velocity and `L¹`
vorticity, with precisely the local velocity integrability needed for distributions. -/
theorem IsCanonicalVelocity.isWeaklyDivergenceFree
    {ω : ℝ → Plane → ℝ} {u : ℝ → Plane → Plane} (hcanonical : IsCanonicalVelocity ω u)
    (hω : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) 1 volume)
    (hu : LocallyIntegrableOn (fun z : ℝ × Plane ↦ u z.1 z.2) WeakEquation.spacetimeSlab) :
    WeakEquation.IsWeaklyDivergenceFree u :=
  ⟨hu, fun _ hψ ↦ WeakEquation.divergenceDensity_integrable hu hψ,
    fun _ hψ ↦ hcanonical.divergenceDensity_integral_eq_zero hω hu hψ⟩

/-- The shared-representative strong `L¹` path supplies the required time slices. -/
theorem IsCanonicalVelocity.isWeaklyDivergenceFree_of_strongL1
    {ω : ℝ → Plane → ℝ} {u : ℝ → Plane → Plane} (hcanonical : IsCanonicalVelocity ω u)
    (hω : StrongLpPath ω 1 le_rfl volume)
    (hu : LocallyIntegrableOn (fun z : ℝ × Plane ↦ u z.1 z.2) WeakEquation.spacetimeSlab) :
    WeakEquation.IsWeaklyDivergenceFree u :=
  hcanonical.isWeaklyDivergenceFree hω.memLp hu

/-- Under the actual canonical and `L¹` conditions, the separate divergence field
adds no hypothesis to the weak momentum formulation of Definition 1.1. -/
theorem isWeakEuler_iff_momentum_of_canonical
    {ω : ℝ → Plane → ℝ} {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    (hcanonical : IsCanonicalVelocity ω u)
    (hω : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) 1 volume) :
    WeakEquation.IsWeakEuler u P ↔ WeakEquation.HasWeakEulerMomentum u P := by
  constructor
  · exact fun h ↦ h.1
  · intro hmomentum
    exact ⟨hmomentum, hcanonical.isWeaklyDivergenceFree hω hmomentum.locallyIntegrable.velocity⟩

end EulerLean.Euler
