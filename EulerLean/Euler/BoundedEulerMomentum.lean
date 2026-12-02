import EulerLean.Euler.SmoothedMomentumCurl
import EulerLean.Euler.SmoothedMomentumDivergence
import EulerLean.Euler.MollifiedMomentumPairing

/-!
# Harmonic normalization of actual bounded canonical momentum

The same actual joint Poisson pressure is used in every test. Actual
divergence and curl of the genuine smoothed time-momentum residual vanish;
its derived boundedness and L6+L2 decay therefore force the residual to be
zero. Genuine absolute triple integrability and the proved first-order test
approximation then recover every compact smooth interior vector test.
-/

noncomputable section

namespace EulerLean.Euler.BoundedEulerMomentum

open Set Filter MeasureTheory WeakEquation BoundedEulerTimeAverages CompactLabelTransport

section Construction

variable {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
  {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
  {X : ℕ → ℝ → C(Labels R, Plane)}
  (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
  {P : ℝ → Plane → ℝ} (hP : JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P)

include h1 hTop hsupport hX hP

theorem local_integrability : LocalEulerIntegrability (BoundedEulerFlow.field w₀ R X) P := by
  have hc : ContinuousOn (Function.uncurry (BoundedEulerFlow.field w₀ R X)) spacetimeSlab :=
    (RegularizedVelocityLimit.limitVelocity_properties h1 hTop hsupport hX).2.1.mono
      (prod_mono Ioo_subset_Icc_self subset_rfl)
  have hopen : IsOpen spacetimeSlab := isOpen_Ioo.prod isOpen_univ
  exact ⟨hc.locallyIntegrableOn hopen.measurableSet,
    (hc.norm.pow 2).locallyIntegrableOn hopen.measurableSet, hP.2.2.1⟩

theorem tested_integrability {φ : ℝ × Plane → Plane} (hφ : IsInteriorTest φ) :
    Integrable (momentumDensity (BoundedEulerFlow.field w₀ R X) P φ) spacetimeVolume :=
  momentumDensity_integrable (local_integrability h1 hTop hsupport hX hP) hφ

/-- Harmonic normalization is discharged for the actual residual; zero
divergence, zero curl, boundedness and decay are all proved dependencies. -/
theorem residual_eq_zero {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hhc : HasCompactSupport h) (hhs : tsupport h ⊆ Ioo (0 : ℝ) 1)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    SmoothedTimeMomentum.residual (BoundedEulerFlow.field w₀ R X) P h ρ = 0 := by
  obtain ⟨ha, hb, hi⟩ := ResidualTensorPairing.memLp_averages h1 hTop hsupport hX hP hh hhc
  exact SmoothedResidual.eq_zero_of_div_curl hρ hc ha hb hi
    (SmoothedMomentumDivergence.divergence_residual_eq_zero h1 hTop hsupport hX hP hh hhc hhs hρ hc)
    (SmoothedMomentumCurl.curl_residual_eq_zero h1 hTop hsupport hX hP hh hhc hhs hρ hc)

/-- The actual constructed field satisfies both genuine unforced Euler
equations, with the same joint pressure and no residual or momentum input. -/
theorem weakEuler : IsWeakEuler (BoundedEulerFlow.field w₀ R X) P := by
  refine ⟨MollifiedMomentumPairing.hasWeakEulerMomentum_of_residuals h1 hTop hsupport hX hP
    (fun h hh hhc hhs ρ hρ hc => residual_eq_zero h1 hTop hsupport hX hP hh hhc hhs hρ hc)
    (local_integrability h1 hTop hsupport hX hP), ?_⟩
  exact BoundedEulerWeakTransport.isWeaklyDivergenceFree h1 hTop hsupport hX

end Construction

/-- Genuine unforced Euler momentum and incompressibility from bounded
compact initial vorticity alone; the family and joint pressure are outputs. -/
theorem exists_bounded_weakEuler {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀) :
    ∃ R > 0, (∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0) ∧
      ∃ X : ℕ → ℝ → C(Labels R, Plane),
        (∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n)) ∧
        ∃ P : ℝ → Plane → ℝ,
          JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P ∧
            IsWeakEuler (BoundedEulerFlow.field w₀ R X) P := by
  obtain ⟨R, hR, hsupp, X, hX, _⟩ := BoundedEulerFlow.exists_limit_regularFlow h1 hTop hc
  obtain ⟨P, _, _, _, _, hP, _⟩ := BoundedEulerTimeAverages.exists_pressure_and_averages h1 hTop hsupp hX
  exact ⟨R, hR, hsupp, X, hX, P, hP, weakEuler h1 hTop hsupp hX hP⟩

end EulerLean.Euler.BoundedEulerMomentum
