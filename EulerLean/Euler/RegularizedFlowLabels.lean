import EulerLean.Euler.RegularizedVelocityFlow

/-!
# Actual configuration labels are trajectories of the whole-plane flow

The label identity follows by genuine Lipschitz ODE uniqueness after taking
the actual continuous evaluation of the Banach-space derivative. The final
existence statement obtains the configuration curve from the audited
Volterra construction, so no configuration, trajectory or flow existence
is an input hypothesis. The kernel remains bounded C¹ with bounded derivative
and trace zero; there is no assertion about the singular Euler kernel.
-/

noncomputable section

namespace EulerLean.Euler.RegularizedVelocityFlow

open Set MeasureTheory PDE.Analysis.ODE
open scoped NNReal

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {μ : Measure Ω} {w : Ω → ℝ} {k : Plane → Plane}
  {Dk : Plane → Plane →L[ℝ] Plane} {L : ℝ≥0} {B : ℝ}

/-- Every label of an actual Banach interaction trajectory agrees with
the actual whole-plane flow at every physical time. -/
theorem label_eq_flowOn (hw : Integrable w μ)
    (hd : ∀ z, HasFDerivAt k (Dk z) z) (hD : Continuous Dk) (hL : ∀ z, ‖Dk z‖ ≤ L)
    (hB : ∀ z, ‖k z‖ ≤ B) {X : ℝ → C(Ω, Plane)} (hX : Continuous X) {a b : ℝ}
    (hconfig : ∀ t ∈ Icc a b, HasDerivAt X
      (RegularizedLagrangianField.interactionForce hw (lipschitzWith_kernel hd hL) hB (X t)) t)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (c : Ω) :
    X t c = flowOn (velocity k w μ X) a b t s (X s c) := by
  apply (isC1FieldOn hw hd hD hL hB hX a b).isLipschitzFieldOn.eq_flowOn_of_hasDerivWithinAt
    subset_rfl hs rfl _ t ht
  intro r hr
  exact (RegularizedLagrangianField.hasDerivAt_label hw (lipschitzWith_kernel hd hL) hB
    (hconfig r hr) c).hasDerivWithinAt

/-- Bounded C¹ trace-zero kernels have actual regularized interaction
configurations and an actual whole-plane measure-preserving invertible RLF.
Every configuration label is identified pointwise with that constructed
flow. All existence and label identities are conclusions. -/
theorem exists_configuration_and_flow (hw : Integrable w μ)
    (hd : ∀ z, HasFDerivAt k (Dk z) z) (hD : Continuous Dk) (hL : ∀ z, ‖Dk z‖ ≤ L)
    (hB : ∀ z, ‖k z‖ ≤ B)
    (htrace : ∀ z, LinearMap.trace ℝ Plane (Dk z).toLinearMap = 0)
    (X₀ : C(Ω, Plane)) :
    ∃ X : ℝ → C(Ω, Plane), Continuous X ∧ X 0 = X₀ ∧
      AbsolutelyContinuousOnInterval X 0 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ c : Ω,
        Integrable (fun d => w d • k (X t c - X t d)) μ ∧
        HasDerivAt (fun s => X s c) (∫ d, w d • k (X t c - X t d) ∂μ) t) ∧
      Flow.IsInvertibleRegularLagrangianFlow (velocity k w μ X)
        (SmoothRegularFlow.forward (velocity k w μ X))
        (SmoothRegularFlow.inverse (velocity k w μ X)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : Ω,
        X t c = SmoothRegularFlow.forward (velocity k w μ X) t (X₀ c) := by
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨X, hcont, hinit, hAC, hconfig, hlabels, _⟩ :=
    RegularizedLagrangianField.exists_integral_trajectory hw (lipschitzWith_kernel hd hL) hB
      ⟨0, hzero⟩ X₀
  refine ⟨X, hcont, hinit, hAC, hlabels,
    isInvertibleRegularLagrangianFlow hw hd hD hL hB htrace hcont, ?_⟩
  intro t ht c
  change X t c = flowOn (velocity k w μ X) 0 1 t 0 (X₀ c)
  simpa only [hinit] using label_eq_flowOn hw hd hD hL hB hcont hconfig hzero ht c

end EulerLean.Euler.RegularizedVelocityFlow
