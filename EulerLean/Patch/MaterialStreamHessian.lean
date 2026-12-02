import EulerLean.Euler.ParametricStreamFunction
import EulerLean.Patch.AdaptedTimeDerivative

/-!
# Actual material Hessians of the constructed stream

Source: the Hessian statement after (7.4), manuscript page 77, and the
definition of B in Lemma 3.2, page 24. The transporting vector is frozen
in space. All derivatives are actual real Fréchet derivatives of the
jointly smooth velocity and its genuinely constructed radial stream.

The helper here assumes global joint smoothness and spatial divergence
zero. The source's smoothness only on moving tubes still needs a local
primitive/localization argument. No full (7.7), temporal K0 estimate,
moment estimate or concentration result is asserted.
-/

noncomputable section

namespace EulerLean.Patch.MaterialStreamHessian

open Set Filter MeasureTheory Euler
open Euler.LocalStreamFunction AdaptedTimeDerivative
open scoped Topology

/-- Restriction of an actual vector-valued spacetime derivative. -/
def restrictVector : (SpaceTime →L[ℝ] Plane) →L[ℝ] (Plane →L[ℝ] Plane) :=
  (ContinuousLinearMap.compL ℝ Plane SpaceTime Plane).flip spatialInjection

@[simp] theorem restrictVector_apply (L : SpaceTime →L[ℝ] Plane) (w : Plane) :
    restrictVector L w = L (0, w) := rfl

/-- The actual spatial Jacobian of the velocity, not an assigned jet. -/
def spatialJacobian (V : SpaceTime → Plane) (p : SpaceTime) : Plane →L[ℝ] Plane :=
  fderiv ℝ (fun x : Plane => V (p.1, x)) p.2

/-- The actual spatial Hessian of the velocity. -/
def spatialHessian (V : SpaceTime → Plane) (p : SpaceTime) : Plane →L[ℝ] Plane →L[ℝ] Plane :=
  fderiv ℝ (fun x : Plane => spatialJacobian V (p.1, x)) p.2

/-- Material differentiation of the true spatial Jacobian at a frozen v. -/
def materialJacobian (V : SpaceTime → Plane) (v : Plane) (p : SpaceTime) : Plane →L[ℝ] Plane :=
  fderiv ℝ (spatialJacobian V) p (1, v)

def materialVelocity (V : SpaceTime → Plane) (v : Plane) (p : SpaceTime) : Plane :=
  fderiv ℝ V p (1, v)

theorem spatialJacobian_eq {V : SpaceTime → Plane} (hV : Differentiable ℝ V) :
    spatialJacobian V = fun p => restrictVector (fderiv ℝ V p) := by
  funext p
  exact ((hV p).hasFDerivAt.comp p.2
    ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv

theorem hasFDerivAt_spatialJacobian {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (p : SpaceTime) :
    HasFDerivAt (spatialJacobian V)
      (restrictVector.comp (fderiv ℝ (fderiv ℝ V) p)) p := by
  rw [spatialJacobian_eq (hV.differentiable (by simp))]
  exact restrictVector.hasFDerivAt.comp p
    ((((contDiff_infty_iff_fderiv.mp hV).2).differentiable (by simp) p).hasFDerivAt)

/-- The true mixed second derivative of V commutes. In terms of the
stream this is the mixed third-derivative commutation needed in (7.4). -/
theorem hasFDerivAt_spatial_materialVelocity {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (t : ℝ) (v x : Plane) :
    HasFDerivAt (fun y : Plane => materialVelocity V v (t, y))
      (materialJacobian V v (t, x)) x := by
  have hD := (((contDiff_infty_iff_fderiv.mp hV).2).differentiable (by simp) (t, x)).hasFDerivAt
  have heval := (ContinuousLinearMap.apply ℝ Plane ((1, v) : SpaceTime)).hasFDerivAt.comp (t, x) hD
  have hs := heval.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  convert! hs using 1
  ext w
  unfold materialJacobian
  rw [(hasFDerivAt_spatialJacobian hV (t, x)).fderiv]
  have hC2 : ContDiffAt ℝ 2 V (t, x) := hV.contDiffAt.of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply,
    restrictVector_apply] using (hC2.isSymmSndFDerivAt (by norm_num)).eq (1, v) (0, w)

/-- The true derivative of the material scalar stream is the one-form of
the true material velocity. Both differentiations are genuine chain rules. -/
theorem fderiv_material_stream {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (b : Plane)
    (hdiv : ∀ t x, LinearMap.trace ℝ Plane (spatialJacobian V (t, x)).toLinearMap = 0)
    (t : ℝ) (v x : Plane) :
    fderiv ℝ (materialScalar (ParametricStreamFunction.stream V b) t v) x =
      formMap (materialVelocity V v (t, x)) := by
  let Ψ := ParametricStreamFunction.stream V b
  have hΨ := ParametricStreamFunction.contDiff_stream hV b
  have hΨ2 : ContDiffAt ℝ 2 Ψ (t, x) := hΨ.contDiffAt.of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have heq : Dx Ψ = fun p => formMap (V p) := by
    funext p
    exact (ParametricStreamFunction.hasFDerivAt_spatial_stream hV b hdiv p.1 p.2).fderiv
  have hd : HasFDerivAt (Dx Ψ) (formMap.comp (fderiv ℝ V (t, x))) (t, x) := by
    rw [heq]
    exact formMap.hasFDerivAt.comp (t, x) ((hV.differentiable (by simp) (t, x)).hasFDerivAt)
  have hmixed := (hasFDerivAt_Dx hΨ2).fderiv.symm.trans hd.fderiv
  ext w
  rw [fderiv_materialScalar_apply hΨ2]
  exact congrArg (fun L : SpaceTime →L[ℝ] Plane →L[ℝ] ℝ => L (1, v) w) hmixed

/-- The actual Hessian is minus perpendicular on each material-Jacobian
output column, represented by the fixed Euclidean stream one-form map. -/
theorem hessian_material_stream {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (b : Plane)
    (hdiv : ∀ t x, LinearMap.trace ℝ Plane (spatialJacobian V (t, x)).toLinearMap = 0)
    (t : ℝ) (v x : Plane) :
    fderiv ℝ (fderiv ℝ (materialScalar (ParametricStreamFunction.stream V b) t v)) x =
      formMap.comp (materialJacobian V v (t, x)) := by
  have heq : fderiv ℝ (materialScalar (ParametricStreamFunction.stream V b) t v) =
      fun y => formMap (materialVelocity V v (t, y)) :=
    funext (fderiv_material_stream hV b hdiv t v)
  rw [heq]
  exact (formMap.hasFDerivAt.comp x (hasFDerivAt_spatial_materialVelocity hV t v x)).fderiv

/-- The explicit physical sign and the columnwise perpendicular action. -/
theorem hessian_material_stream_apply {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (b : Plane)
    (hdiv : ∀ t x, LinearMap.trace ℝ Plane (spatialJacobian V (t, x)).toLinearMap = 0)
    (t : ℝ) (v x a c : Plane) :
    fderiv ℝ (fderiv ℝ (materialScalar (ParametricStreamFunction.stream V b) t v)) x a c =
      inner ℝ (-perp (materialJacobian V v (t, x) a)) c := by
  rw [hessian_material_stream hV b hdiv]
  rfl

/-- The actual Hessian norm equals the actual material-Jacobian norm,
with coefficient one; the perpendicular/Riesz operation is isometric. -/
theorem norm_hessian_material_stream {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (b : Plane)
    (hdiv : ∀ t x, LinearMap.trace ℝ Plane (spatialJacobian V (t, x)).toLinearMap = 0)
    (t : ℝ) (v x : Plane) :
    ‖fderiv ℝ (fderiv ℝ (materialScalar (ParametricStreamFunction.stream V b) t v)) x‖ =
      ‖materialJacobian V v (t, x)‖ := by
  rw [hessian_material_stream hV b hdiv, norm_formMap_comp]

theorem norm_hessian_material_stream_le {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (b : Plane)
    (hdiv : ∀ t x, LinearMap.trace ℝ Plane (spatialJacobian V (t, x)).toLinearMap = 0)
    (t : ℝ) (v x : Plane) {B : ℝ} (hB : ‖materialJacobian V v (t, x)‖ ≤ B) :
    ‖fderiv ℝ (fderiv ℝ (materialScalar (ParametricStreamFunction.stream V b) t v)) x‖ ≤ B := by
  rw [norm_hessian_material_stream hV b hdiv]
  exact hB

theorem spatialHessian_eq {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (p : SpaceTime) :
    spatialHessian V p = (fderiv ℝ (spatialJacobian V) p).comp spatialInjection := by
  have hd : HasFDerivAt (spatialJacobian V) (fderiv ℝ (spatialJacobian V) p) p :=
    (hasFDerivAt_spatialJacobian hV p).differentiableAt.hasFDerivAt
  have hinj : HasFDerivAt (𝕜 := ℝ) (fun y : Plane => (p.1, y)) spatialInjection p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  exact (hd.comp p.2 hinj).fderiv

/-- Changing only the frozen transporting vector has exactly the spatial
Hessian error. In particular there is no derivative of that vector here. -/
theorem materialJacobian_sub {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (p : SpaceTime) (v b' : Plane) :
    materialJacobian V b' p - materialJacobian V v p = spatialHessian V p (b' - v) := by
  unfold materialJacobian
  rw [← map_sub]
  have heq : ((1, b') : SpaceTime) - (1, v) = spatialInjection (b' - v) := by
    ext <;> simp
  rw [heq, spatialHessian_eq hV]
  rfl

theorem norm_materialJacobian_sub_le {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (p : SpaceTime) (v b' : Plane) :
    ‖materialJacobian V b' p - materialJacobian V v p‖ ≤
      ‖spatialHessian V p‖ * ‖b' - v‖ := by
  rw [materialJacobian_sub hV]
  exact (spatialHessian V p).le_opNorm (b' - v)

/-- The actual source B and H bounds imply the corresponding Hessian
bound when the frozen point velocity is replaced by a centroid velocity.
Both constants bound genuine derivatives of V, not a desired stream jet. -/
theorem norm_hessian_material_stream_le_change_velocity {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (b : Plane)
    (hdiv : ∀ t x, LinearMap.trace ℝ Plane (spatialJacobian V (t, x)).toLinearMap = 0)
    (t : ℝ) (v b' x : Plane) {B H : ℝ}
    (hB : ‖materialJacobian V v (t, x)‖ ≤ B) (hH : ‖spatialHessian V (t, x)‖ ≤ H) :
    ‖fderiv ℝ (fderiv ℝ (materialScalar (ParametricStreamFunction.stream V b) t b')) x‖ ≤
      B + ‖b' - v‖ * H := by
  rw [norm_hessian_material_stream hV b hdiv]
  calc
    ‖materialJacobian V b' (t, x)‖ =
        ‖(materialJacobian V b' (t, x) - materialJacobian V v (t, x)) +
          materialJacobian V v (t, x)‖ := by congr 1; abel
    _ ≤ ‖materialJacobian V b' (t, x) - materialJacobian V v (t, x)‖ +
        ‖materialJacobian V v (t, x)‖ := norm_add_le _ _
    _ ≤ H * ‖b' - v‖ + B := add_le_add
      ((norm_materialJacobian_sub_le hV (t, x) v b').trans
        (mul_le_mul_of_nonneg_right hH (norm_nonneg _))) hB
    _ = B + ‖b' - v‖ * H := by ring

end EulerLean.Patch.MaterialStreamHessian
