import EulerLean.Foundation.MaterialDirectionSpatialDerivative
import EulerLean.Patch.MaterialStreamHessian
import EulerLean.Patch.CenteredLocalStreamC1
import EulerLean.Patch.LocalStreamSpatialContinuity

/-!
# Actual material-stream Hessians from first-order time regularity

Source PDF pp.76--78, the Hessian after (7.4) and the quadratic material
remainder in (7.5). The ORIGINAL scalar and velocity are jointly C1 on
the actual open domain, and the ACTUAL spatial velocity Jacobian is C1.
The actual stream relation identifies the scalar's original spatial
first derivative; true mixed differentiation in a frozen direction then
proves its material derivative and Hessian.

The fixed one-form map is isometric, so the Hessian norm equals the
ACTUAL material-Jacobian norm with coefficient ONE. Its genuine spatial
C2 regularity is also DERIVED, for the later Taylor estimate. Radial
wrappers discharge every stream hypothesis by actual compact integration
and Poincare. No pure second-time derivative, joint time C2/infinity,
assigned jet, material bound or Taylor/support conclusion is assumed.
-/

noncomputable section
namespace EulerLean.Patch.MaterialStreamHessianC1
open Set Filter Euler Euler.LocalStreamFunction AdaptedTimeDerivative MaterialStreamHessian
open scoped Topology

theorem hasFDerivAt_material_stream {S : Set SpaceTime} (hS : IsOpen S)
    {Ψ : SpaceTime → ℝ} {V : SpaceTime → Plane}
    (hΨ : ContDiffOn ℝ 1 Ψ S) (hV : ContDiffOn ℝ 1 V S)
    (hStream : ∀ p ∈ S, Dx Ψ p=formMap (V p))
    {p : SpaceTime} (hp : p ∈ S) (v : Plane) :
    HasFDerivAt (materialScalar Ψ p.1 v) (formMap (materialVelocity V v p)) p.2 := by
  have hDx : ContDiffOn ℝ 1 (Dx Ψ) S :=
    (formMap.contDiff.comp_contDiffOn hV).congr (fun p hp => hStream p hp)
  have hd := MaterialDirectionSpatialDerivative.hasFDerivAt_material hS hΨ hDx hp v
  have he : Dx Ψ =ᶠ[𝓝 p] fun q => formMap (V q) := by
    filter_upwards [hS.mem_nhds hp] with q hq
    exact hStream q hq
  have hD : HasFDerivAt (Dx Ψ) (formMap.comp (fderiv ℝ V p)) p :=
    (formMap.hasFDerivAt.comp p ((hV.contDiffAt (hS.mem_nhds hp)).differentiableAt
      (by norm_num)).hasFDerivAt).congr_of_eventuallyEq he
  change HasFDerivAt (materialScalar Ψ p.1 v) ((fderiv ℝ (Dx Ψ) p) (1,v)) p.2 at hd
  rw [hD.fderiv,ContinuousLinearMap.comp_apply] at hd
  exact hd

theorem hessian_material_stream {S : Set SpaceTime} (hS : IsOpen S)
    {Ψ : SpaceTime → ℝ} {V : SpaceTime → Plane}
    (hΨ : ContDiffOn ℝ 1 Ψ S) (hV : ContDiffOn ℝ 1 V S)
    (hG : ContDiffOn ℝ 1 (spatialJacobian V) S)
    (hStream : ∀ p ∈ S, Dx Ψ p=formMap (V p))
    {p : SpaceTime} (hp : p ∈ S) (v : Plane) :
    fderiv ℝ (fderiv ℝ (materialScalar Ψ p.1 v)) p.2=formMap.comp (materialJacobian V v p) := by
  have he : fderiv ℝ (materialScalar Ψ p.1 v) =ᶠ[𝓝 p.2]
      fun y => formMap (materialVelocity V v (p.1,y)) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hS.mem_nhds hp)] with y hy
    exact (hasFDerivAt_material_stream hS hΨ hV hStream hy v).fderiv
  have hd := MaterialDirectionSpatialDerivative.hasFDerivAt_material hS hV hG hp v
  exact ((formMap.hasFDerivAt.comp p.2 hd).congr_of_eventuallyEq he).fderiv

theorem norm_hessian_material_stream {S : Set SpaceTime} (hS : IsOpen S)
    {Ψ : SpaceTime → ℝ} {V : SpaceTime → Plane}
    (hΨ : ContDiffOn ℝ 1 Ψ S) (hV : ContDiffOn ℝ 1 V S)
    (hG : ContDiffOn ℝ 1 (spatialJacobian V) S)
    (hStream : ∀ p ∈ S, Dx Ψ p=formMap (V p))
    {p : SpaceTime} (hp : p ∈ S) (v : Plane) :
    ‖fderiv ℝ (fderiv ℝ (materialScalar Ψ p.1 v)) p.2‖=‖materialJacobian V v p‖ := by
  rw [hessian_material_stream hS hΨ hV hG hStream hp v,norm_formMap_comp]

theorem contDiffOn_material_scalar {S : Set SpaceTime} (hS : IsOpen S)
    {Ψ : SpaceTime → ℝ} {V : SpaceTime → Plane}
    (hΨ : ContDiffOn ℝ 1 Ψ S) (hV : ContDiffOn ℝ 1 V S)
    (hG : ContDiffOn ℝ 1 (spatialJacobian V) S)
    (hStream : ∀ p ∈ S, Dx Ψ p=formMap (V p)) (t : ℝ) (v : Plane) :
    ContDiffOn ℝ 2 (materialScalar Ψ t v) {x : Plane | (t,x) ∈ S} := by
  let U := {x : Plane | (t,x) ∈ S}
  have hU : IsOpen U := hS.preimage (continuous_const.prodMk continuous_id)
  have hMFD (x : Plane) (hx : x ∈ U) :=
    MaterialDirectionSpatialDerivative.hasFDerivAt_material hS hV hG hx v
  have hMC : ContinuousOn (fun x : Plane => materialJacobian V v (t,x)) U :=
    ((hG.continuousOn_fderiv_of_isOpen hS (by norm_num)).clm_apply
      (continuousOn_const (c := ((1,v) : SpaceTime)))).comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h)
  have hM1 : ContDiffOn ℝ 1 (fun x => materialVelocity V v (t,x)) U := by
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hU).mpr
    refine ⟨fun x hx => (hMFD x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact contDiffOn_zero.mpr (hMC.congr (fun x hx => (hMFD x hx).fderiv))
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hU).mpr
  refine ⟨fun x hx => (hasFDerivAt_material_stream hS hΨ hV hStream hx v).differentiableAt.differentiableWithinAt,
    by simp,?_⟩
  exact (formMap.contDiff.comp_contDiffOn hM1).congr
    (fun x hx => (hasFDerivAt_material_stream hS hΨ hV hStream hx v).fderiv)

theorem norm_hessian_radial_stream {I : Set ℝ} (hI : IsOpen I) {b : Plane} {r : ℝ} (hr : 0 < r)
    {V : SpaceTime → Plane} (hV : ContDiffOn ℝ 1 V (I ×ˢ Metric.ball b r))
    (hG : ContDiffOn ℝ 1 (spatialJacobian V) (I ×ˢ Metric.ball b r))
    (hSlice : ∀ t ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V (t,x)) (Metric.ball b r))
    (hdiv : ∀ t ∈ I, ∀ x ∈ Metric.ball b r,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun y => V (t,y)) x).toLinearMap=0)
    {p : SpaceTime} (hp : p ∈ I ×ˢ Metric.ball b r) (v : Plane) :
    ‖fderiv ℝ (fderiv ℝ (materialScalar (ParametricStreamFunction.stream V b) p.1 v)) p.2‖=
      ‖materialJacobian V v p‖ := by
  have hΨ := CenteredLocalStreamC1.contDiffOn_stream hI hr hV
  have hStream := (LocalStreamSpatialContinuity.spatial_properties hr hSlice hdiv).2
  exact norm_hessian_material_stream (hI.prod Metric.isOpen_ball) hΨ hV hG
    (fun p hp => (hStream p hp).1) hp v

theorem contDiffOn_material_radial_scalar {I : Set ℝ} (hI : IsOpen I) {b : Plane} {r : ℝ} (hr : 0 < r)
    {V : SpaceTime → Plane} (hV : ContDiffOn ℝ 1 V (I ×ˢ Metric.ball b r))
    (hG : ContDiffOn ℝ 1 (spatialJacobian V) (I ×ˢ Metric.ball b r))
    (hSlice : ∀ t ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V (t,x)) (Metric.ball b r))
    (hdiv : ∀ t ∈ I, ∀ x ∈ Metric.ball b r,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun y => V (t,y)) x).toLinearMap=0)
    {t : ℝ} (ht : t ∈ I) (v : Plane) :
    ContDiffOn ℝ 2 (materialScalar (ParametricStreamFunction.stream V b) t v) (Metric.ball b r) := by
  have hΨ := CenteredLocalStreamC1.contDiffOn_stream hI hr hV
  have hStream := (LocalStreamSpatialContinuity.spatial_properties hr hSlice hdiv).2
  have hh := contDiffOn_material_scalar (hI.prod Metric.isOpen_ball) hΨ hV hG
    (fun p hp => (hStream p hp).1) t v
  apply hh.mono
  intro x hx
  exact ⟨ht,hx⟩

end EulerLean.Patch.MaterialStreamHessianC1
