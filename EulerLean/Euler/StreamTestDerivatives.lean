import EulerLean.Euler.ConvectionIntegration
import EulerLean.Euler.WeakEquation

/-!
# Actual joint stream tests and their mixed time derivative

A scalar interior test gives the actual vector test J grad_x ψ. Joint
smoothness and support containment follow from the actual spacetime
Fréchet derivative and a fixed real linear restriction/Riesz map. The
time derivative commutes with this spatial stream construction by symmetry
of the genuine second Fréchet derivative. The scalar time derivative is
itself an interior test, with support contained in the original support.

There is no assigned mixed derivative, assumed gradient regularity, PDE
identity, or import from the patch geometry. All smoothness indices are
explicitly real C∞ rather than analytic.
-/

noncomputable section

namespace EulerLean.Euler.StreamTestDerivatives

open Set Filter WeakEquation
open scoped Topology

abbrev SpaceTime := ℝ × Plane

/-- Restriction of a genuine spacetime covector to spatial directions. -/
def spatialPart : (SpaceTime →L[ℝ] ℝ) →L[ℝ] (Plane →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ Plane SpaceTime ℝ).flip
    ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane))

@[simp] theorem spatialPart_apply (L : SpaceTime →L[ℝ] ℝ) (v : Plane) :
    spatialPart L v = L (0, v) := rfl

/-- The fixed linear operation taking a spacetime derivative to its
counterclockwise spatial stream vector. -/
def streamOperator : (SpaceTime →L[ℝ] ℝ) →L[ℝ] Plane :=
  (ContinuousLinearMap.mul ℝ Plane Complex.I).comp
    ((InnerProductSpace.toDual ℝ Plane).symm.toLinearIsometry.toContinuousLinearMap.comp spatialPart)

/-- The actual spatial stream vector, defined with the actual slice gradient. -/
def streamTest (ψ : SpaceTime → ℝ) (p : SpaceTime) : Plane :=
  perp (gradient (fun z : Plane => ψ (p.1, z)) p.2)

/-- The actual scalar time derivative of the spacetime test. -/
def scalarTimeDerivative (ψ : SpaceTime → ℝ) (p : SpaceTime) : ℝ :=
  fderiv ℝ ψ p (1, 0)

theorem fderiv_spatial_slice {ψ : SpaceTime → ℝ} {p : SpaceTime}
    (hψ : DifferentiableAt ℝ ψ p) :
    fderiv ℝ (fun z : Plane => ψ (p.1, z)) p.2 = spatialPart (fderiv ℝ ψ p) :=
  (hψ.hasFDerivAt.comp p.2
    ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv

theorem streamTest_eq {ψ : SpaceTime → ℝ} (hψ : Differentiable ℝ ψ) :
    streamTest ψ = fun p => streamOperator (fderiv ℝ ψ p) := by
  funext p
  unfold streamTest gradient
  rw [fderiv_spatial_slice (hψ p)]
  rfl

theorem contDiff_streamTest {ψ : SpaceTime → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (streamTest ψ) := by
  rw [streamTest_eq (hψ.differentiable (by simp))]
  exact streamOperator.contDiff.comp ((contDiff_infty_iff_fderiv.mp hψ).2)

theorem tsupport_streamTest_subset {ψ : SpaceTime → ℝ} (hψ : Differentiable ℝ ψ) :
    tsupport (streamTest ψ) ⊆ tsupport ψ := by
  rw [streamTest_eq hψ]
  exact (tsupport_comp_subset (g := streamOperator) (map_zero _) _).trans (tsupport_fderiv_subset ℝ)

theorem isInteriorTest_streamTest {ψ : SpaceTime → ℝ} (hψ : IsInteriorTest ψ) :
    IsInteriorTest (streamTest ψ) := by
  have hs := tsupport_streamTest_subset (hψ.smooth.differentiable (by simp))
  exact ⟨contDiff_streamTest hψ.smooth,
    hψ.compactSupport.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hψ.support_subset⟩

theorem contDiff_scalarTimeDerivative {ψ : SpaceTime → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (scalarTimeDerivative ψ) :=
  ((contDiff_infty_iff_fderiv.mp hψ).2).clm_apply contDiff_const

theorem tsupport_scalarTimeDerivative_subset (ψ : SpaceTime → ℝ) :
    tsupport (scalarTimeDerivative ψ) ⊆ tsupport ψ :=
  tsupport_fderiv_apply_subset ℝ (1, 0)

theorem isInteriorTest_scalarTimeDerivative {ψ : SpaceTime → ℝ} (hψ : IsInteriorTest ψ) :
    IsInteriorTest (scalarTimeDerivative ψ) :=
  ⟨contDiff_scalarTimeDerivative hψ.smooth, hψ.compactSupport.fderiv_apply ℝ (1, 0),
    (tsupport_scalarTimeDerivative_subset ψ).trans hψ.support_subset⟩

/-- Every scalar stream test is genuinely solenoidal; this is the actual
spatial slice trace, proved by the smooth spatial Hessian symmetry. -/
theorem spatialTestDivergence_streamTest {ψ : SpaceTime → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (p : SpaceTime) :
    spatialTestDivergence (streamTest ψ) p = 0 := by
  have hslice : ContDiff ℝ (⊤ : ℕ∞) (fun z : Plane => ψ (p.1, z)) :=
    hψ.comp (contDiff_const.prodMk contDiff_id)
  have htrace : LinearMap.trace ℝ Plane
      (fderiv ℝ (fun z : Plane => streamTest ψ (p.1, z)) p.2).toLinearMap = 0 :=
    ConvectionIntegration.trace_fderiv_streamTest hslice p.2
  have hinj : HasFDerivAt (𝕜 := ℝ) (fun z : Plane => (p.1, z))
      ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hd := (((contDiff_streamTest hψ).differentiable (by simp)) p).hasFDerivAt.comp p.2 hinj
  have heq : fderiv ℝ (fun z : Plane => streamTest ψ (p.1, z)) p.2 =
      (fderiv ℝ (streamTest ψ) p).comp
        ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)) := hd.fderiv
  rw [heq, JacobianArea.trace_coordinates] at htrace
  exact htrace

/-- Actual differentiation of the joint stream field, with its Fréchet
derivative derived through the fixed linear stream operator. -/
theorem hasFDerivAt_streamTest {ψ : SpaceTime → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (p : SpaceTime) :
    HasFDerivAt (streamTest ψ)
      (streamOperator.comp (fderiv ℝ (fderiv ℝ ψ) p)) p := by
  have hd := streamOperator.hasFDerivAt.comp p
    ((((contDiff_infty_iff_fderiv.mp hψ).2).differentiable (by simp)) p).hasFDerivAt
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun z =>
    congrFun (streamTest_eq (hψ.differentiable (by simp))) z)

/-- Mixed differentiation uses the actual symmetric spacetime Hessian:
Dx(∂tψ)[v] = D²ψ[(1,0),(0,v)]. -/
theorem fderiv_spatial_scalarTimeDerivative {ψ : SpaceTime → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (p : SpaceTime) :
    fderiv ℝ (fun z : Plane => scalarTimeDerivative ψ (p.1, z)) p.2 =
      spatialPart (fderiv ℝ (fderiv ℝ ψ) p (1, 0)) := by
  have hDP := ((((contDiff_infty_iff_fderiv.mp hψ).2).differentiable (by simp)) p).hasFDerivAt
  have heval := (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : SpaceTime)).hasFDerivAt.comp p hDP
  have hinj : HasFDerivAt (𝕜 := ℝ) (fun z : Plane => (p.1, z))
      ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hs := heval.comp p.2 hinj
  have heq : fderiv ℝ (fun z : Plane => scalarTimeDerivative ψ (p.1, z)) p.2 =
      ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : SpaceTime)).comp
        (fderiv ℝ (fderiv ℝ ψ) p)).comp
          ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)) := hs.fderiv
  have hC2 : ContDiffAt ℝ 2 ψ p := hψ.contDiffAt.of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  ext v
  rw [heq]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply, spatialPart_apply]
    using (hC2.isSymmSndFDerivAt (by norm_num)).eq ((0, v) : SpaceTime) (1, 0)

/-- The genuine time derivative of J grad_x ψ equals J grad_x ∂tψ. -/
theorem timeTestDerivative_streamTest {ψ : SpaceTime → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (p : SpaceTime) :
    timeTestDerivative (streamTest ψ) p = streamTest (scalarTimeDerivative ψ) p := by
  rw [timeTestDerivative, (hasFDerivAt_streamTest hψ p).fderiv]
  unfold streamTest gradient
  rw [fderiv_spatial_scalarTimeDerivative hψ p]
  rfl

theorem timeTestDerivative_streamTest_apply {ψ : SpaceTime → ℝ}
    (hψ : IsInteriorTest ψ) (t : ℝ) (x : Plane) :
    timeTestDerivative (streamTest ψ) (t, x) =
      perp (gradient (fun z : Plane => fderiv ℝ ψ (t, z) (1, 0)) x) :=
  timeTestDerivative_streamTest hψ.smooth (t, x)

theorem isInteriorTest_timeTestDerivative_streamTest {ψ : SpaceTime → ℝ} (hψ : IsInteriorTest ψ) :
    IsInteriorTest (timeTestDerivative (streamTest ψ)) := by
  have heq : timeTestDerivative (streamTest ψ) = streamTest (scalarTimeDerivative ψ) :=
    funext (timeTestDerivative_streamTest hψ.smooth)
  rw [heq]
  exact isInteriorTest_streamTest (isInteriorTest_scalarTimeDerivative hψ)

end EulerLean.Euler.StreamTestDerivatives
