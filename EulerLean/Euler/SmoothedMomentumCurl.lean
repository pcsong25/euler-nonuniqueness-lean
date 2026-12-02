import EulerLean.Euler.SmoothedResidualDifferentiation
import EulerLean.Euler.SmoothedTimeMomentum
import EulerLean.Euler.TensorMomentumTests
import EulerLean.Euler.BoundedEulerSolenoidalMomentum
import EulerLean.Euler.ResidualTensorPairing

/-!
# Curl of the actual smoothed momentum residual

The two coordinate derivative kernels combine to the negative of the genuine
reflected scalar stream test. The pressure contribution therefore vanishes
pointwise, and the constructed transport's actual solenoidal momentum identity
supplies the zero pairing. All derivatives below are real Fréchet derivatives.
-/

noncomputable section

namespace EulerLean.Euler.SmoothedMomentumCurl

open Set Filter MeasureTheory WeakEquation CompactLabelTransport SmoothedResidual
open scoped Topology ENNReal

/-- Coordinate testing recovers the physical counterclockwise curl. -/
theorem curlMap_eq_inner (T : Plane →L[ℝ] Plane) :
    PlanarConvection.curlMap T = inner ℝ (T 1) Complex.I - inner ℝ (T Complex.I) 1 := by
  simp [PlanarConvection.curlMap_apply, Complex.inner]

/-- The coordinate curl test equals the negative of the actual stream of
the reflected scalar tensor. Reflection determines this minus sign. -/
theorem vectorTest_sub_eq_neg_streamTest {h : ℝ → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (x : Plane) :
    (fun p => TensorMomentumTests.vectorTest h (directionalKernel ρ 1) x Complex.I p -
      TensorMomentumTests.vectorTest h (directionalKernel ρ Complex.I) x 1 p) =
        -TensorMomentumTests.streamTest h ρ x := by
  funext p
  rw [Pi.neg_apply, TensorMomentumTests.streamTest_eq hh hρ]
  apply Complex.ext <;>
    simp [TensorMomentumTests.vectorTest, InteriorTensorTests.tensor,
      TensorMomentumTests.spatialVector, TensorMomentumTests.reflectedKernel,
      directionalKernel, perp_re, perp_im,
      ConvectionIntegration.gradient_re, ConvectionIntegration.gradient_im]

/-- Weak momentum is linear in the actual differentiable test. -/
theorem momentumDensity_sub (u : ℝ → Plane → Plane) (P : ℝ → Plane → ℝ)
    {φ ψ : ℝ × Plane → Plane} (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ)
    (p : ℝ × Plane) :
    momentumDensity u P (φ - ψ) p = momentumDensity u P φ p - momentumDensity u P ψ p := by
  simp only [momentumDensity, timeTestDerivative, spatialTestDivergence, spatialTestDerivative]
  rw [fderiv_sub (hφ p) (hψ p)]
  simp only [sub_apply, inner_sub_right, Complex.sub_re, Complex.sub_im]
  ring

theorem momentumDensity_neg (u : ℝ → Plane → Plane) (P : ℝ → Plane → ℝ)
    {φ : ℝ × Plane → Plane} (hφ : Differentiable ℝ φ) (p : ℝ × Plane) :
    momentumDensity u P (-φ) p = -momentumDensity u P φ p := by
  simp only [momentumDensity, timeTestDerivative, spatialTestDivergence, spatialTestDerivative]
  rw [(hφ p).hasFDerivAt.neg.fderiv]
  simp only [neg_apply, inner_neg_right, Complex.neg_re, Complex.neg_im]
  ring

/-- The pressure disappears from this genuine scalar stream test, with no
regularity or Poisson assumption needed for the pointwise cancellation. -/
theorem momentumDensity_stream_pressure_eq (u : ℝ → Plane → Plane) (P : ℝ → Plane → ℝ)
    {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (x : Plane) (p : ℝ × Plane) :
    momentumDensity u P (TensorMomentumTests.streamTest h ρ x) p =
      momentumDensity u (fun _ _ => 0) (TensorMomentumTests.streamTest h ρ x) p := by
  unfold momentumDensity
  rw [TensorMomentumTests.spatialTestDivergence_streamTest hh hρ]
  simp

/-- The two derivative-kernel vector densities combine to minus the actual
stream density. Every derivative in this linearity step is justified by
the genuine smoothness of the tests. -/
theorem momentumDensity_curl_combination (u : ℝ → Plane → Plane) (P : ℝ → Plane → ℝ)
    {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (x : Plane) (p : ℝ × Plane) :
    momentumDensity u P (TensorMomentumTests.vectorTest h (directionalKernel ρ 1) x Complex.I) p -
      momentumDensity u P (TensorMomentumTests.vectorTest h (directionalKernel ρ Complex.I) x 1) p =
        -momentumDensity u P (TensorMomentumTests.streamTest h ρ x) p := by
  have hφ : ContDiff ℝ (⊤ : ℕ∞)
      (TensorMomentumTests.vectorTest h (directionalKernel ρ 1) x Complex.I) :=
    InteriorTensorTests.contDiff_tensor hh
    (TensorMomentumTests.contDiff_spatialVector (contDiff_directionalKernel hρ 1) x Complex.I)
  have hψ : ContDiff ℝ (⊤ : ℕ∞)
      (TensorMomentumTests.vectorTest h (directionalKernel ρ Complex.I) x 1) :=
    InteriorTensorTests.contDiff_tensor hh
    (TensorMomentumTests.contDiff_spatialVector (contDiff_directionalKernel hρ Complex.I) x 1)
  have hs : ContDiff ℝ (⊤ : ℕ∞) (TensorMomentumTests.streamTest h ρ x) :=
    StreamTestDerivatives.contDiff_streamTest
    (InteriorTensorTests.contDiff_tensor hh (TensorMomentumTests.contDiff_reflectedKernel hρ x))
  rw [← momentumDensity_sub u P (hφ.differentiable (by simp)) (hψ.differentiable (by simp)) p]
  have heq := vectorTest_sub_eq_neg_streamTest hh hρ x
  change momentumDensity u P (fun z =>
    TensorMomentumTests.vectorTest h (directionalKernel ρ 1) x Complex.I z -
      TensorMomentumTests.vectorTest h (directionalKernel ρ Complex.I) x 1 z) p = _
  rw [heq]
  exact momentumDensity_neg u P (hs.differentiable (by simp)) p

/-- The actual constructed velocity obeys the genuine reflected stream
pairing with any pressure, since the pressure term cancels pointwise. -/
theorem constructed_stream_momentum {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {X : ℕ → ℝ → C(Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
    (P : ℝ → Plane → ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hhc : HasCompactSupport h) (hhs : tsupport h ⊆ Ioo (0 : ℝ) 1)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    Integrable (momentumDensity (BoundedEulerFlow.field w₀ R X) P
      (TensorMomentumTests.streamTest h ρ x)) spacetimeVolume ∧
      (∫ p, momentumDensity (BoundedEulerFlow.field w₀ R X) P
        (TensorMomentumTests.streamTest h ρ x) p ∂spacetimeVolume) = 0 := by
  have hs := BoundedEulerSolenoidalMomentum.stream_momentum h1 hTop hsupport hX
    (TensorMomentumTests.isInteriorTest_scalarTest hh hhc hhs hρ hc x)
  have heq : momentumDensity (BoundedEulerFlow.field w₀ R X) P
      (TensorMomentumTests.streamTest h ρ x) =
    momentumDensity (BoundedEulerFlow.field w₀ R X) (fun _ _ => 0)
      (TensorMomentumTests.streamTest h ρ x) :=
    funext (momentumDensity_stream_pressure_eq _ P hh hρ x)
  rw [heq]
  exact hs

/-- The actual curl combination has a genuine integrable density and zero
integral. This follows from vorticity transport through the proved stream
momentum equation, rather than an assumed residual or momentum identity. -/
theorem constructed_curl_combination_momentum {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {X : ℕ → ℝ → C(Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
    (P : ℝ → Plane → ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hhc : HasCompactSupport h) (hhs : tsupport h ⊆ Ioo (0 : ℝ) 1)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    let f := fun p =>
      momentumDensity (BoundedEulerFlow.field w₀ R X) P
        (TensorMomentumTests.vectorTest h (directionalKernel ρ 1) x Complex.I) p -
      momentumDensity (BoundedEulerFlow.field w₀ R X) P
        (TensorMomentumTests.vectorTest h (directionalKernel ρ Complex.I) x 1) p
    Integrable f spacetimeVolume ∧ (∫ p, f p ∂spacetimeVolume) = 0 := by
  have hs := constructed_stream_momentum h1 hTop hsupport hX P hh hhc hhs hρ hc x
  have heq : (fun p =>
      momentumDensity (BoundedEulerFlow.field w₀ R X) P
        (TensorMomentumTests.vectorTest h (directionalKernel ρ 1) x Complex.I) p -
      momentumDensity (BoundedEulerFlow.field w₀ R X) P
        (TensorMomentumTests.vectorTest h (directionalKernel ρ Complex.I) x 1) p) =
      fun p => -momentumDensity (BoundedEulerFlow.field w₀ R X) P
        (TensorMomentumTests.streamTest h ρ x) p :=
    funext (momentumDensity_curl_combination _ P hh hρ x)
  dsimp only
  rw [heq]
  exact ⟨hs.1.neg, by rw [integral_neg, hs.2, neg_zero]⟩

/-- The actual smoothed time-momentum residual of the constructed bounded
canonical transport has zero physical curl. The same genuine joint pressure
is fixed before all interior time weights and all compact spatial kernels;
all spatial norm and integrability prerequisites are derived from the initial
data and that pressure, rather than supplied as momentum hypotheses. -/
theorem curl_residual_eq_zero {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {X : ℕ → ℝ → C(Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
    {P : ℝ → Plane → ℝ}
    (hP : BoundedEulerTimeAverages.JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P)
    {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hhc : HasCompactSupport h) (hhs : tsupport h ⊆ Ioo (0 : ℝ) 1)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    PlanarConvection.curlMap
      (fderiv ℝ (SmoothedTimeMomentum.residual (BoundedEulerFlow.field w₀ R X) P h ρ) x) = 0 := by
  have hfirst := ResidualTensorPairing.inner_fderiv_residual_eq_momentum
    h1 hTop hsupport hX hP hh hhc hρ hc x 1 Complex.I
  have hsecond := ResidualTensorPairing.inner_fderiv_residual_eq_momentum
    h1 hTop hsupport hX hP hh hhc hρ hc x Complex.I 1
  have hzero := constructed_curl_combination_momentum
    h1 hTop hsupport hX P hh hhc hhs hρ hc x
  rw [curlMap_eq_inner, hfirst.2, hsecond.2, ← integral_sub hfirst.1 hsecond.1]
  exact hzero.2

end EulerLean.Euler.SmoothedMomentumCurl
