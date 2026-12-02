import EulerLean.Euler.BoundedEulerWeakTransport
import EulerLean.Euler.CanonicalConvection
import EulerLean.Euler.CanonicalLinearPairing
import EulerLean.Euler.InteriorTransport
import EulerLean.Euler.InteriorTestStream

/-!
# Genuine solenoidal weak momentum of the constructed bounded transport

Actual canonical curl and genuine rough convection identify both spatial
pairings with −2π times the scalar transport density. Absolute integrability
permits Fubini in physical time, and actual weak vorticity transport gives
zero. The constructed compact scalar primitive extends this to every genuine
solenoidal interior vector test. No pressure or full momentum is asserted.
-/

noncomputable section

namespace EulerLean.Euler.BoundedEulerSolenoidalMomentum

open Set Filter MeasureTheory CompactLabelTransport WeakEquation
open scoped Topology ENNReal

section Construction

variable {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
  {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
  {X : ℕ → ℝ → C(Labels R, Plane)}
  (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))

include h1 hTop hsupport hX

theorem spatial_stream_identity {ψ : ℝ × Plane → ℝ} (hψ : IsInteriorTest ψ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ x : Plane, momentumDensity (BoundedEulerFlow.field w₀ R X) (fun _ _ => 0)
      (StreamTestDerivatives.streamTest ψ) (t, x)) =
      -(2 * Real.pi) * ∫ x : Plane, transportDensity (BoundedEulerTransport.vorticity w₀ R X)
        (BoundedEulerFlow.field w₀ R X) ψ (t, x) := by
  let u := BoundedEulerFlow.field w₀ R X
  let ω := BoundedEulerTransport.vorticity w₀ R X
  let φ := StreamTestDerivatives.streamTest ψ
  have hφ := StreamTestDerivatives.isInteriorTest_streamTest hψ
  have hl := CanonicalLinearPairing.linear_stream_pairing
    (BoundedEulerTransport.isCanonicalVelocity h1 hTop hsupport hX)
    (BoundedEulerTransport.memLp_vorticity h1 hTop hsupport hX 1) hψ ht
  have hc := CanonicalConvection.constructed_convection_stream_test h1 hTop hsupport hX ht
    (contDiff_spatialSlice hψ.smooth t) (hasCompactSupport_spatialSlice hψ.compactSupport t)
  have hspace (x : Plane) :
      fderiv ℝ (ConvectionIntegration.streamTest (fun z => ψ (t, z))) x (u t x) =
        spatialTestDerivative φ (t, x) (u t x) := by
    have hd := (hφ.smooth.differentiable (by simp) (t, x)).hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    have heq : fderiv ℝ (ConvectionIntegration.streamTest (fun z => ψ (t, z))) x =
        (fderiv ℝ φ (t, x)).comp
          ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)) := hd.fderiv
    exact congrArg (fun L : Plane →L[ℝ] Plane => L (u t x)) heq
  have hmom : (fun x : Plane => momentumDensity u (fun _ _ => 0) φ (t, x)) =
      (fun x => inner ℝ (u t x) (timeTestDerivative φ (t, x)) +
        inner ℝ (u t x) (fderiv ℝ (ConvectionIntegration.streamTest (fun z => ψ (t, z))) x (u t x))) := by
    funext x
    simp only [momentumDensity, zero_mul, add_zero, hspace x]
  have htrans : (fun x : Plane => transportDensity ω u ψ (t, x)) =
      (fun x => ω t x * fderiv ℝ ψ (t, x) (1, 0) +
        ω t x * fderiv ℝ (fun z => ψ (t, z)) x (u t x)) := by
    funext x
    rw [transportDensity, mul_add, fderiv_spatialSlice hψ.smooth]
  change (∫ x : Plane, momentumDensity u (fun _ _ => 0) φ (t, x)) =
    -(2 * Real.pi) * ∫ x : Plane, transportDensity ω u ψ (t, x)
  rw [hmom, integral_add hl.1 hc.1, htrans, integral_add hl.2.1 hc.2.1, hl.2.2, hc.2.2]
  ring

theorem stream_momentum {ψ : ℝ × Plane → ℝ} (hψ : IsInteriorTest ψ) :
    Integrable (momentumDensity (BoundedEulerFlow.field w₀ R X) (fun _ _ => 0)
      (StreamTestDerivatives.streamTest ψ)) spacetimeVolume ∧
      (∫ z, momentumDensity (BoundedEulerFlow.field w₀ R X) (fun _ _ => 0)
        (StreamTestDerivatives.streamTest ψ) z ∂spacetimeVolume) = 0 := by
  let u := BoundedEulerFlow.field w₀ R X
  let ω := BoundedEulerTransport.vorticity w₀ R X
  let φ := StreamTestDerivatives.streamTest ψ
  have huc : ContinuousOn (Function.uncurry u) spacetimeSlab :=
    (RegularizedVelocityLimit.limitVelocity_properties h1 hTop hsupport hX).2.1.mono
      (prod_mono Ioo_subset_Icc_self subset_rfl)
  have hopen : IsOpen spacetimeSlab := isOpen_Ioo.prod isOpen_univ
  have hlocal : LocalEulerIntegrability u (fun _ _ => 0) :=
    ⟨huc.locallyIntegrableOn hopen.measurableSet,
      (huc.norm.pow 2).locallyIntegrableOn hopen.measurableSet,
      (continuousOn_const : ContinuousOn (fun _ : ℝ × Plane => (0 : ℝ)) spacetimeSlab).locallyIntegrableOn
        hopen.measurableSet⟩
  have hleft := momentumDensity_integrable hlocal (StreamTestDerivatives.isInteriorTest_streamTest hψ)
  have hright := (BoundedEulerWeakTransport.weak_and_renormalized_transport h1 hTop hsupport hX).1.interior_eq hψ
  have hleftprod : Integrable (momentumDensity u (fun _ _ => 0) φ)
      (((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).prod (volume : Measure Plane)) := by
    rwa [← Flow.spacetimeVolume_eq_restrictedTime_prod]
  have hrightprod : Integrable (transportDensity ω u ψ)
      (((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).prod (volume : Measure Plane)) := by
    rw [← Flow.spacetimeVolume_eq_restrictedTime_prod]
    exact hright.1
  refine ⟨hleft, ?_⟩
  calc
    (∫ z, momentumDensity u (fun _ _ => 0) φ z ∂spacetimeVolume) =
        ∫ t in Ioo (0 : ℝ) 1, ∫ x : Plane, momentumDensity u (fun _ _ => 0) φ (t, x) := by
      rw [Flow.spacetimeVolume_eq_restrictedTime_prod]
      exact integral_prod _ hleftprod
    _ = ∫ t in Ioo (0 : ℝ) 1,
        -(2 * Real.pi) * ∫ x : Plane, transportDensity ω u ψ (t, x) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact spatial_stream_identity h1 hTop hsupport hX hψ (Ioo_subset_Icc_self ht)
    _ = -(2 * Real.pi) * ∫ z, transportDensity ω u ψ z ∂spacetimeVolume := by
      rw [integral_const_mul, Flow.spacetimeVolume_eq_restrictedTime_prod, integral_prod _ hrightprod]
    _ = 0 := by rw [hright.2, mul_zero]

/-- Every genuine compact solenoidal vector test is covered by the actual
constructed compact scalar primitive; it is not an extra test-class premise. -/
theorem solenoidal_momentum {φ : ℝ × Plane → Plane} (hφ : IsInteriorTest φ)
    (hdiv : ∀ p : ℝ × Plane, spatialTestDivergence φ p = 0) :
    Integrable (momentumDensity (BoundedEulerFlow.field w₀ R X) (fun _ _ => 0) φ) spacetimeVolume ∧
      (∫ z, momentumDensity (BoundedEulerFlow.field w₀ R X) (fun _ _ => 0) φ z ∂spacetimeVolume) = 0 := by
  obtain ⟨ψ, hψ, hgrad⟩ := InteriorTestStream.exists_scalar_interior_stream hφ hdiv
  have heq : StreamTestDerivatives.streamTest ψ = φ := funext fun p => hgrad p.1 p.2
  simpa only [heq] using stream_momentum h1 hTop hsupport hX hψ

end Construction

/-- The actual family and all projected momentum identities are constructed
from the bounded compact initial datum alone. This is solenoidal momentum;
the full tested equation with an actual spacetime pressure remains separate. -/
theorem exists_bounded_solenoidal_transport {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀) :
    ∃ R > 0, (∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0) ∧
      ∃ X : ℕ → ℝ → C(Labels R, Plane),
        (∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n)) ∧
        Flow.IsInvertibleRegularLagrangianFlow (BoundedEulerFlow.field w₀ R X)
          (BoundedEulerFlow.forward w₀ R X) (BoundedEulerFlow.inverse w₀ R X) ∧
        IsCanonicalVelocity (BoundedEulerTransport.vorticity w₀ R X) (BoundedEulerFlow.field w₀ R X) ∧
        ∀ φ : ℝ × Plane → Plane, IsInteriorTest φ →
          (∀ p : ℝ × Plane, spatialTestDivergence φ p = 0) →
          Integrable (momentumDensity (BoundedEulerFlow.field w₀ R X) (fun _ _ => 0) φ) spacetimeVolume ∧
            (∫ z, momentumDensity (BoundedEulerFlow.field w₀ R X) (fun _ _ => 0) φ z ∂spacetimeVolume) = 0 := by
  obtain ⟨R, hR, hsupp, X, hX, hf⟩ := BoundedEulerFlow.exists_limit_regularFlow h1 hTop hc
  exact ⟨R, hR, hsupp, X, hX, hf.regularFlow,
    BoundedEulerTransport.isCanonicalVelocity h1 hTop hsupp hX,
    fun _ hφ hdiv => solenoidal_momentum h1 hTop hsupp hX hφ hdiv⟩

end EulerLean.Euler.BoundedEulerSolenoidalMomentum
