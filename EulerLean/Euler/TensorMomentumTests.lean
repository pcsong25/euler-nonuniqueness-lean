import EulerLean.Euler.InteriorTensorTests
import EulerLean.Euler.StreamTestDerivatives

/-!
# Genuine translated tensor tests and their momentum densities

The spatial scalar test is literally y ↦ rho(x-y), and its derivative is
proved by the real chain rule. Multiplication by a fixed real planar vector
and a smooth compact interior time factor gives actual interior tests.
Their time, spatial and divergence derivatives yield the exact weak
momentum density, including both negative signs from reflection. Scalar
stream tests are also actual smooth compact solenoidal interior tests.
These are pointwise calculus identities; no Fubini, PDE, or tested-integral
conclusion is assumed or asserted.
-/

noncomputable section

namespace EulerLean.Euler.TensorMomentumTests

open Set Filter WeakEquation InteriorTensorTests
open scoped Topology

def reflectedKernel (ρ : Plane → ℝ) (x y : Plane) : ℝ := ρ (x - y)

def spatialVector (ρ : Plane → ℝ) (x e y : Plane) : Plane := reflectedKernel ρ x y • e

def vectorTest (h : ℝ → ℝ) (ρ : Plane → ℝ) (x e : Plane) : ℝ × Plane → Plane :=
  tensor h (spatialVector ρ x e)

def scalarTest (h : ℝ → ℝ) (ρ : Plane → ℝ) (x : Plane) : ℝ × Plane → ℝ :=
  tensor h (reflectedKernel ρ x)

theorem contDiff_reflectedKernel {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (x : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (reflectedKernel ρ x) :=
  hρ.comp (contDiff_const.sub contDiff_id)

theorem hasCompactSupport_reflectedKernel {ρ : Plane → ℝ} (hc : HasCompactSupport ρ) (x : Plane) :
    HasCompactSupport (reflectedKernel ρ x) := hc.comp_homeomorph (Homeomorph.subLeft x)

/-- The reflection contributes an actual minus sign to the real derivative. -/
theorem hasFDerivAt_reflectedKernel {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (x y : Plane) : HasFDerivAt (reflectedKernel ρ x) (-(fderiv ℝ ρ (x - y))) y := by
  have hd : HasFDerivAt (reflectedKernel ρ x)
      ((fderiv ℝ ρ (x - y)).comp (0 - ContinuousLinearMap.id ℝ Plane)) y :=
    ((hρ.differentiable (by simp)) (x - y)).hasFDerivAt.comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  have heq : (fderiv ℝ ρ (x - y)).comp (0 - ContinuousLinearMap.id ℝ Plane) =
      -(fderiv ℝ ρ (x - y)) := by ext v; simp
  rwa [heq] at hd

theorem fderiv_reflectedKernel {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (x y : Plane) :
    fderiv ℝ (reflectedKernel ρ x) y = -(fderiv ℝ ρ (x - y)) :=
  (hasFDerivAt_reflectedKernel hρ x y).fderiv

theorem gradient_reflectedKernel {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (x y : Plane) :
    gradient (reflectedKernel ρ x) y = -(gradient ρ (x - y)) := by
  unfold gradient
  rw [fderiv_reflectedKernel hρ x y, map_neg]

theorem contDiff_spatialVector {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (x e : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (spatialVector ρ x e) :=
  (contDiff_reflectedKernel hρ x).smul contDiff_const

theorem hasCompactSupport_spatialVector {ρ : Plane → ℝ} (hc : HasCompactSupport ρ) (x e : Plane) :
    HasCompactSupport (spatialVector ρ x e) :=
  (hasCompactSupport_reflectedKernel hc x).comp_left (g := fun r : ℝ => r • e) (by simp)

theorem fderiv_spatialVector_apply {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (x e y v : Plane) : fderiv ℝ (spatialVector ρ x e) y v = -(fderiv ℝ ρ (x - y) v) • e := by
  change fderiv ℝ (fun z => reflectedKernel ρ x z • e) y v = _
  rw [((hasFDerivAt_reflectedKernel hρ x y).smul_const e).fderiv]
  rfl

theorem isInteriorTest_vectorTest {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hhc : HasCompactSupport h) (hhs : tsupport h ⊆ Ioo (0 : ℝ) 1)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x e : Plane) :
    IsInteriorTest (vectorTest h ρ x e) :=
  isInteriorTest_tensor hh hhc hhs (contDiff_spatialVector hρ x e) (hasCompactSupport_spatialVector hc x e)

theorem isInteriorTest_scalarTest {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hhc : HasCompactSupport h) (hhs : tsupport h ⊆ Ioo (0 : ℝ) 1)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    IsInteriorTest (scalarTest h ρ x) :=
  isInteriorTest_tensor hh hhc hhs (contDiff_reflectedKernel hρ x) (hasCompactSupport_reflectedKernel hc x)

theorem timeTestDerivative_vectorTest {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (x e : Plane) (p : ℝ × Plane) :
    timeTestDerivative (vectorTest h ρ x e) p = (deriv h p.1 * ρ (x - p.2)) • e := by
  change fderiv ℝ (tensor h (spatialVector ρ x e)) p (1, 0) = _
  rw [time_derivative_tensor (hh.of_le (by simp)) ((contDiff_spatialVector hρ x e).of_le (by simp))]
  simp only [spatialVector, reflectedKernel, smul_smul]

theorem spatialTestDerivative_vectorTest {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (x e : Plane) (p : ℝ × Plane) (v : Plane) :
    spatialTestDerivative (vectorTest h ρ x e) p v = -(h p.1 * fderiv ℝ ρ (x - p.2) v) • e := by
  change fderiv ℝ (tensor h (spatialVector ρ x e)) p (0, v) = _
  rw [spatial_derivative_tensor (hh.of_le (by simp)) ((contDiff_spatialVector hρ x e).of_le (by simp)),
    fderiv_spatialVector_apply hρ]
  simp only [smul_smul, mul_neg]

theorem spatialTestDivergence_vectorTest {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (x e : Plane) (p : ℝ × Plane) :
    spatialTestDivergence (vectorTest h ρ x e) p = -(h p.1 * fderiv ℝ ρ (x - p.2) e) := by
  unfold spatialTestDivergence
  rw [spatialTestDerivative_vectorTest hh hρ, spatialTestDerivative_vectorTest hh hρ,
    ConvectionIntegration.fderiv_apply_coordinates ρ (x - p.2) e]
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- Exact pointwise weak momentum density; u and P need no regularity for
this algebraic identity, while every derivative of the test is genuine. -/
theorem momentumDensity_vectorTest (u : ℝ → Plane → Plane) (P : ℝ → Plane → ℝ)
    {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (x e : Plane) (p : ℝ × Plane) :
    momentumDensity u P (vectorTest h ρ x e) p =
      deriv h p.1 * ρ (x - p.2) * inner ℝ (u p.1 p.2) e -
        h p.1 * fderiv ℝ ρ (x - p.2) (u p.1 p.2) * inner ℝ (u p.1 p.2) e -
        h p.1 * P p.1 p.2 * fderiv ℝ ρ (x - p.2) e := by
  unfold momentumDensity
  rw [timeTestDerivative_vectorTest hh hρ, spatialTestDerivative_vectorTest hh hρ,
    spatialTestDivergence_vectorTest hh hρ]
  simp only [inner_smul_right, mul_neg]
  ring

/-- The scalar tensor has the actual expected time derivative. -/
theorem time_derivative_scalarTest {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (x : Plane) (p : ℝ × Plane) :
    fderiv ℝ (scalarTest h ρ x) p (1, 0) = deriv h p.1 * ρ (x - p.2) := by
  exact time_derivative_tensor (hh.of_le (by simp))
    ((contDiff_reflectedKernel hρ x).of_le (by simp)) p

theorem spatial_derivative_scalarTest {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (x : Plane) (p : ℝ × Plane) (v : Plane) :
    fderiv ℝ (scalarTest h ρ x) p (0, v) = -(h p.1 * fderiv ℝ ρ (x - p.2) v) := by
  change fderiv ℝ (tensor h (reflectedKernel ρ x)) p (0, v) = _
  rw [spatial_derivative_tensor (hh.of_le (by simp)) ((contDiff_reflectedKernel hρ x).of_le (by simp)),
    fderiv_reflectedKernel hρ]
  simp only [neg_apply, smul_eq_mul, mul_neg]

/-- The actual counterclockwise stream of the scalar interior tensor. -/
def streamTest (h : ℝ → ℝ) (ρ : Plane → ℝ) (x : Plane) : ℝ × Plane → Plane :=
  StreamTestDerivatives.streamTest (scalarTest h ρ x)

/-- The scalar slice has its actual gradient, including the reflection sign. -/
theorem gradient_scalarTest_slice {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (x : Plane) (p : ℝ × Plane) :
    gradient (fun y : Plane => scalarTest h ρ x (p.1, y)) p.2 =
      -(h p.1) • gradient ρ (x - p.2) := by
  have hd (v : Plane) : fderiv ℝ (fun y : Plane => scalarTest h ρ x (p.1, y)) p.2 v =
      -(h p.1 * fderiv ℝ ρ (x - p.2) v) := by
    change fderiv ℝ (fun y : Plane => tensor h (reflectedKernel ρ x) (p.1, y)) p.2 v = _
    rw [StreamTestDerivatives.fderiv_spatial_slice
      ((contDiff_tensor hh (contDiff_reflectedKernel hρ x)).differentiable (by simp) p)]
    exact spatial_derivative_scalarTest hh hρ x p v
  apply Complex.ext
  · rw [ConvectionIntegration.gradient_re, hd]
    simp only [Complex.smul_re, smul_eq_mul, ConvectionIntegration.gradient_re, neg_mul]
  · rw [ConvectionIntegration.gradient_im, hd]
    simp only [Complex.smul_im, smul_eq_mul, ConvectionIntegration.gradient_im, neg_mul]

theorem streamTest_eq {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (x : Plane) (p : ℝ × Plane) :
    streamTest h ρ x p = -(h p.1) • perp (gradient ρ (x - p.2)) := by
  change perp (gradient (fun y : Plane => scalarTest h ρ x (p.1, y)) p.2) = _
  rw [gradient_scalarTest_slice hh hρ]
  simp only [perp, mul_smul_comm]

/-- The exact rotated-gradient pairing used in physical curl tests. -/
theorem inner_streamTest {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (x : Plane) (p : ℝ × Plane) (a : Plane) :
    inner ℝ a (streamTest h ρ x p) = h p.1 * fderiv ℝ ρ (x - p.2) (perp a) := by
  rw [streamTest_eq hh hρ, ConvectionIntegration.fderiv_apply_coordinates]
  simp only [inner_smul_right, Complex.inner, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, perp_re, perp_im,
    ConvectionIntegration.gradient_re, ConvectionIntegration.gradient_im]
  ring

theorem isInteriorTest_streamTest {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hhc : HasCompactSupport h) (hhs : tsupport h ⊆ Ioo (0 : ℝ) 1)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    IsInteriorTest (streamTest h ρ x) :=
  StreamTestDerivatives.isInteriorTest_streamTest (isInteriorTest_scalarTest hh hhc hhs hρ hc x)

theorem spatialTestDivergence_streamTest {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (x : Plane) (p : ℝ × Plane) :
    spatialTestDivergence (streamTest h ρ x) p = 0 :=
  StreamTestDerivatives.spatialTestDivergence_streamTest
    (contDiff_tensor hh (contDiff_reflectedKernel hρ x)) p

end EulerLean.Euler.TensorMomentumTests
