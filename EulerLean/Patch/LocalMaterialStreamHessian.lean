import EulerLean.Patch.MaterialStreamHessian
import EulerLean.Patch.LocalStreamExtension
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Local material Hessians of the actual radial stream

Source: Lemma 3.2, page 24, and the Hessian identity after (7.4), page 77.
The transporting velocity is frozen in space. Only the supplied open time
and spatial neighborhood is used for the divergence-free identity.
-/

noncomputable section

namespace EulerLean.Patch.LocalMaterialStreamHessian

open Set Filter MeasureTheory Euler Euler.LocalStreamFunction
open AdaptedTimeDerivative MaterialStreamHessian
open scoped Topology

theorem spatial_stream_eq_on_ball {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) {I : Set ℝ} {b : Plane} {r : ℝ} (hr : 0 < r)
    (hdiv : ∀ t ∈ I, ∀ x ∈ Metric.ball b r,
      LinearMap.trace ℝ Plane (spatialJacobian V (t, x)).toLinearMap = 0)
    {t : ℝ} (ht : t ∈ I) {x : Plane} (hx : x ∈ Metric.ball b r) :
    Dx (ParametricStreamFunction.stream V b) (t, x) = formMap (V (t, x)) := by
  exact (LocalStreamFunction.hasFDerivAt_stream hr
    (fun z _ => ((ParametricStreamFunction.contDiff_spatial_slice hV t).differentiable (by simp) z).hasFDerivAt)
    (hdiv t ht) hx).fderiv

theorem fderiv_material_stream_on_ball {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) {I : Set ℝ} (hI : IsOpen I)
    {b : Plane} {r : ℝ} (hr : 0 < r)
    (hdiv : ∀ t ∈ I, ∀ x ∈ Metric.ball b r,
      LinearMap.trace ℝ Plane (spatialJacobian V (t, x)).toLinearMap = 0)
    {t : ℝ} (ht : t ∈ I) (v : Plane) {x : Plane} (hx : x ∈ Metric.ball b r) :
    fderiv ℝ (materialScalar (ParametricStreamFunction.stream V b) t v) x =
      formMap (materialVelocity V v (t, x)) := by
  let Ψ := ParametricStreamFunction.stream V b
  have hΨ := ParametricStreamFunction.contDiff_stream hV b
  have hΨ2 : ContDiffAt ℝ 2 Ψ (t, x) := hΨ.contDiffAt.of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have heq : Dx Ψ =ᶠ[𝓝 (t, x)] fun p => formMap (V p) := by
    filter_upwards [(hI.prod Metric.isOpen_ball).mem_nhds (show (t, x) ∈ I ×ˢ Metric.ball b r from ⟨ht, hx⟩)] with p hp
    exact spatial_stream_eq_on_ball hV hr hdiv hp.1 hp.2
  have hd : HasFDerivAt (Dx Ψ) (formMap.comp (fderiv ℝ V (t, x))) (t, x) :=
    (formMap.hasFDerivAt.comp (t, x) ((hV.differentiable (by simp) (t, x)).hasFDerivAt)).congr_of_eventuallyEq heq
  have hmixed := (hasFDerivAt_Dx hΨ2).fderiv.symm.trans hd.fderiv
  ext w
  rw [fderiv_materialScalar_apply hΨ2]
  exact congrArg (fun L : SpaceTime →L[ℝ] Plane →L[ℝ] ℝ => L (1, v) w) hmixed

/-- Global smoothness of V is used only for this intermediate lemma.
Divergence zero is needed solely on the actual provided open product. -/
theorem hessian_material_stream_on_ball {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) {I : Set ℝ} (hI : IsOpen I)
    {b : Plane} {r : ℝ} (hr : 0 < r)
    (hdiv : ∀ t ∈ I, ∀ x ∈ Metric.ball b r,
      LinearMap.trace ℝ Plane (spatialJacobian V (t, x)).toLinearMap = 0)
    {t : ℝ} (ht : t ∈ I) (v : Plane) {x : Plane} (hx : x ∈ Metric.ball b r) :
    fderiv ℝ (fderiv ℝ (materialScalar (ParametricStreamFunction.stream V b) t v)) x =
      formMap.comp (materialJacobian V v (t, x)) := by
  have heq : fderiv ℝ (materialScalar (ParametricStreamFunction.stream V b) t v) =ᶠ[𝓝 x]
      fun y => formMap (materialVelocity V v (t, y)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact fderiv_material_stream_on_ball hV hI hr hdiv ht v hy
  exact ((formMap.hasFDerivAt.comp x (hasFDerivAt_spatial_materialVelocity hV t v x)).congr_of_eventuallyEq heq).fderiv

theorem spatialJacobian_eventuallyEq {V W : SpaceTime → Plane} {p : SpaceTime}
    (heq : V =ᶠ[𝓝 p] W) : spatialJacobian V =ᶠ[𝓝 p] spatialJacobian W := by
  filter_upwards [heq.eventuallyEq_nhds] with q hq
  exact (hq.comp_tendsto ((continuous_const.prodMk continuous_id).tendsto q.2)).fderiv_eq

theorem materialScalar_eventuallyEq {P Q : SpaceTime → ℝ} {t : ℝ} {x : Plane}
    (heq : P =ᶠ[𝓝 (t, x)] Q) (v : Plane) :
    materialScalar P t v =ᶠ[𝓝 x] materialScalar Q t v := by
  have hinj : Tendsto (fun y : Plane => (t, y)) (𝓝 x) (𝓝 (t, x)) :=
    (continuous_const.prodMk continuous_id).tendsto x
  filter_upwards [(heq.fderiv (𝕜 := ℝ)).comp_tendsto hinj] with y hy
  exact congrArg (fun L : SpaceTime →L[ℝ] ℝ => L (1, v)) hy

/-- Actual local smoothness of the material scalar is derived from the
constructed joint stream; it is not a temporal-regularity assumption. -/
theorem contDiffAt_materialScalar {V : SpaceTime → Plane} {I : Set ℝ} (hI : IsOpen I)
    {b : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (I ×ˢ Metric.ball b r))
    {t : ℝ} (ht : t ∈ I) (v : Plane) {x : Plane} (hx : x ∈ Metric.ball b r) :
    ContDiffAt ℝ (⊤ : ℕ∞) (materialScalar (ParametricStreamFunction.stream V b) t v) x := by
  have hΨ := LocalStreamExtension.contDiffAt_stream hI hr hV ht hx
  have hD := hΨ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hinj : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Plane => (t, y)) x :=
    (contDiff_const.prodMk contDiff_id).contDiffAt
  exact (hD.comp x hinj).clm_apply contDiffAt_const

theorem contDiffOn_materialScalar {V : SpaceTime → Plane} {I : Set ℝ} (hI : IsOpen I)
    {b : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (I ×ˢ Metric.ball b r))
    {t : ℝ} (ht : t ∈ I) (v : Plane) :
    ContDiffOn ℝ (⊤ : ℕ∞) (materialScalar (ParametricStreamFunction.stream V b) t v)
      (Metric.ball b r) :=
  fun _ hx => (contDiffAt_materialScalar hI hr hV ht v hx).contDiffWithinAt

/-- The actual local source identity. The field is required to be smooth
and divergence-free only on the provided open time product and ball. Its
actual radial stream, rather than an assigned potential, is differentiated. -/
theorem hessian_material_stream {V : SpaceTime → Plane} {I : Set ℝ} (hI : IsOpen I)
    {b : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (I ×ˢ Metric.ball b r))
    (hdiv : ∀ t ∈ I, ∀ x ∈ Metric.ball b r,
      LinearMap.trace ℝ Plane (spatialJacobian V (t, x)).toLinearMap = 0)
    {t : ℝ} (ht : t ∈ I) (v : Plane) {x : Plane} (hx : x ∈ Metric.ball b r) :
    fderiv ℝ (fderiv ℝ (materialScalar (ParametricStreamFunction.stream V b) t v)) x =
      formMap.comp (materialJacobian V v (t, x)) := by
  obtain ⟨J, s, W, hJ, htJ, hJI, hs, hsr, hxJ, hW, heq⟩ :=
    LocalStreamExtension.exists_smooth_extension hI hr hV ht hx
  have hopen : IsOpen (J ×ˢ Metric.ball b s) := hJ.prod Metric.isOpen_ball
  have hVW : V =ᶠ[𝓝 (t, x)] W := by
    filter_upwards [hopen.mem_nhds (show (t, x) ∈ J ×ˢ Metric.ball b s from ⟨htJ, hxJ⟩)] with p hp
    exact (heq hp).symm
  have hJac : materialJacobian V v (t, x) = materialJacobian W v (t, x) :=
    congrArg (fun L : SpaceTime →L[ℝ] Plane →L[ℝ] Plane => L (1, v))
      (spatialJacobian_eventuallyEq hVW).fderiv_eq
  have hdivW : ∀ u ∈ J, ∀ y ∈ Metric.ball b s,
      LinearMap.trace ℝ Plane (spatialJacobian W (u, y)).toLinearMap = 0 := by
    intro u hu y hy
    have hWV : W =ᶠ[𝓝 (u, y)] V := by
      filter_upwards [hopen.mem_nhds (show (u, y) ∈ J ×ˢ Metric.ball b s from ⟨hu, hy⟩)] with p hp
      exact heq hp
    rw [(spatialJacobian_eventuallyEq hWV).eq_of_nhds]
    exact hdiv u (hJI hu) y (Metric.ball_subset_ball hsr.le hy)
  have hstream : ParametricStreamFunction.stream V b =ᶠ[𝓝 (t, x)]
      ParametricStreamFunction.stream W b := by
    filter_upwards [hopen.mem_nhds (show (t, x) ∈ J ×ˢ Metric.ball b s from ⟨htJ, hxJ⟩)] with p hp
    exact LocalStreamExtension.stream_eq_of_eqOn hs (fun p hp => (heq hp).symm) hp.1 hp.2
  calc
    fderiv ℝ (fderiv ℝ (materialScalar (ParametricStreamFunction.stream V b) t v)) x =
        fderiv ℝ (fderiv ℝ (materialScalar (ParametricStreamFunction.stream W b) t v)) x :=
      (materialScalar_eventuallyEq hstream v).fderiv.fderiv_eq
    _ = formMap.comp (materialJacobian W v (t, x)) :=
      hessian_material_stream_on_ball hW hJ hs hdivW htJ v hxJ
    _ = formMap.comp (materialJacobian V v (t, x)) := by rw [← hJac]

/-- The source material-Jacobian bound B controls the actual scalar
material Hessian with exact coefficient one on the supplied tube product. -/
theorem norm_hessian_material_stream {V : SpaceTime → Plane} {I : Set ℝ} (hI : IsOpen I)
    {b : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (I ×ˢ Metric.ball b r))
    (hdiv : ∀ t ∈ I, ∀ x ∈ Metric.ball b r,
      LinearMap.trace ℝ Plane (spatialJacobian V (t, x)).toLinearMap = 0)
    {t : ℝ} (ht : t ∈ I) (v : Plane) {x : Plane} (hx : x ∈ Metric.ball b r) :
    ‖fderiv ℝ (fderiv ℝ (materialScalar (ParametricStreamFunction.stream V b) t v)) x‖ =
      ‖materialJacobian V v (t, x)‖ := by
  rw [hessian_material_stream hI hr hV hdiv ht v hx, norm_formMap_comp]

theorem norm_hessian_material_stream_le {V : SpaceTime → Plane} {I : Set ℝ} (hI : IsOpen I)
    {b : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (I ×ˢ Metric.ball b r))
    (hdiv : ∀ t ∈ I, ∀ x ∈ Metric.ball b r,
      LinearMap.trace ℝ Plane (spatialJacobian V (t, x)).toLinearMap = 0)
    {t : ℝ} (ht : t ∈ I) (v : Plane) {x : Plane} (hx : x ∈ Metric.ball b r)
    {B : ℝ} (hB : ‖materialJacobian V v (t, x)‖ ≤ B) :
    ‖fderiv ℝ (fderiv ℝ (materialScalar (ParametricStreamFunction.stream V b) t v)) x‖ ≤ B := by
  rw [norm_hessian_material_stream hI hr hV hdiv ht v hx]
  exact hB

/-- The source B plus the true spatial Hessian error controls replacement
of the frozen point velocity by the centroid velocity, using only local
regularity on the supplied product. -/
theorem norm_hessian_material_stream_le_change_velocity
    {V : SpaceTime → Plane} {I : Set ℝ} (hI : IsOpen I)
    {b : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (I ×ˢ Metric.ball b r))
    (hdiv : ∀ t ∈ I, ∀ x ∈ Metric.ball b r,
      LinearMap.trace ℝ Plane (spatialJacobian V (t, x)).toLinearMap = 0)
    {t : ℝ} (ht : t ∈ I) (v b' : Plane) {x : Plane} (hx : x ∈ Metric.ball b r)
    {B H : ℝ} (hB : ‖materialJacobian V v (t, x)‖ ≤ B)
    (hH : ‖spatialHessian V (t, x)‖ ≤ H) :
    ‖fderiv ℝ (fderiv ℝ (materialScalar (ParametricStreamFunction.stream V b) t b')) x‖ ≤
      B + ‖b' - v‖ * H := by
  rw [norm_hessian_material_stream hI hr hV hdiv ht b' hx]
  obtain ⟨J, s, W, hJ, htJ, _, _, _, hxJ, hW, heq⟩ :=
    LocalStreamExtension.exists_smooth_extension hI hr hV ht hx
  have hVW : V =ᶠ[𝓝 (t, x)] W := by
    filter_upwards [(hJ.prod Metric.isOpen_ball).mem_nhds
      (show (t, x) ∈ J ×ˢ Metric.ball b s from ⟨htJ, hxJ⟩)] with p hp
    exact (heq hp).symm
  have hD := spatialJacobian_eventuallyEq hVW
  have hMat (w : Plane) : materialJacobian V w (t, x) = materialJacobian W w (t, x) :=
    congrArg (fun L : SpaceTime →L[ℝ] Plane →L[ℝ] Plane => L (1, w)) hD.fderiv_eq
  have hHess : spatialHessian V (t, x) = spatialHessian W (t, x) :=
    (hD.comp_tendsto ((continuous_const.prodMk continuous_id).tendsto x)).fderiv_eq
  have hsub := norm_materialJacobian_sub_le hW (t, x) v b'
  rw [← hMat b', ← hMat v, ← hHess] at hsub
  calc
    ‖materialJacobian V b' (t, x)‖ =
        ‖(materialJacobian V b' (t, x) - materialJacobian V v (t, x)) +
          materialJacobian V v (t, x)‖ := by congr 1; abel
    _ ≤ ‖materialJacobian V b' (t, x) - materialJacobian V v (t, x)‖ +
        ‖materialJacobian V v (t, x)‖ := norm_add_le _ _
    _ ≤ H * ‖b' - v‖ + B := add_le_add
      (hsub.trans (mul_le_mul_of_nonneg_right hH (norm_nonneg _))) hB
    _ = B + ‖b' - v‖ * H := by ring

end EulerLean.Patch.LocalMaterialStreamHessian
