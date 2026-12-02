import EulerLean.Patch.AdaptedTotalTimeBounds
import EulerLean.Patch.CenteredStreamRate

/-!
# Original local stream in the actual total-correction time bound

Source: PDF page 78, the temporal estimate following (7.6). The ORIGINAL
provided joint C3 scalar is retained. Its actual stream germ determines
the spatial one-form and, by genuine mixed derivatives, its material
Hessian. No equality of scalar gauges, prescribed scalar Hessian, global
field regularity, or global divergence hypothesis is supplied.
The pointwise calculus theorem uses genuine selected center/angle/Omega
jets; deriving their common a.e. set from physical transport and estimating
their errors and integrated source cost are separate applications.
-/

noncomputable section
namespace EulerLean.Patch.ActualAdaptedTimeBounds

open Set Filter Euler Euler.LocalStreamFunction
open AdaptedRadius AdaptedTimeDerivative AdaptedDerivativeBounds MaterialStreamHessian
open AdaptedInteractionTimeBounds AdaptedTotalTimeBounds
open scoped Topology

/-- The actual first derivative of the original material scalar follows
from its genuine spatial one-form germ and true mixed-partial symmetry. -/
theorem fderiv_materialScalar_of_stream {P : SpaceTime → ℝ} {V : SpaceTime → Plane}
    {t : ℝ} {x : Plane} (hP : ContDiffAt ℝ 2 P (t, x)) (hV : DifferentiableAt ℝ V (t, x))
    (hstream : ∀ᶠ p in 𝓝 (t, x), perp (gradient (fun y : Plane => P (p.1, y)) p.2) = V p)
    (v : Plane) :
    fderiv ℝ (materialScalar P t v) x = formMap (materialVelocity V v (t, x)) := by
  have heq : Dx P =ᶠ[𝓝 (t, x)] fun p => formMap (V p) :=
    hstream.mono fun p hp => CenteredStreamRate.Dx_eq_formMap hp
  have hd : HasFDerivAt (Dx P) (formMap.comp (fderiv ℝ V (t, x))) (t, x) :=
    (formMap.hasFDerivAt.comp (t, x) hV.hasFDerivAt).congr_of_eventuallyEq heq
  have hmixed := (hasFDerivAt_Dx hP).fderiv.symm.trans hd.fderiv
  ext w
  rw [fderiv_materialScalar_apply hP]
  exact congrArg (fun L : SpaceTime →L[ℝ] Plane →L[ℝ] ℝ => L (1, v) w) hmixed

/-- Local smooth velocity data give the actual spatial derivative of its
material velocity. A true smooth extension is used only to differentiate
the original germ, without assuming a global field or divergence equation. -/
theorem hasFDerivAt_spatial_materialVelocity_local {V : SpaceTime → Plane}
    {I : Set ℝ} (hI : IsOpen I) {b : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (I ×ˢ Metric.ball b r))
    {t : ℝ} (ht : t ∈ I) (v : Plane) {x : Plane} (hx : x ∈ Metric.ball b r) :
    HasFDerivAt (fun y : Plane => materialVelocity V v (t, y)) (materialJacobian V v (t, x)) x := by
  obtain ⟨J, s, W, hJ, htJ, _, _, _, hxJ, hW, heq⟩ :=
    LocalStreamExtension.exists_smooth_extension hI hr hV ht hx
  have hVW : V =ᶠ[𝓝 (t, x)] W := by
    filter_upwards [(hJ.prod Metric.isOpen_ball).mem_nhds
      (show (t, x) ∈ J ×ˢ Metric.ball b s from ⟨htJ, hxJ⟩)] with p hp
    exact (heq hp).symm
  have hmat : materialJacobian V v (t, x) = materialJacobian W v (t, x) :=
    congrArg (fun L : SpaceTime →L[ℝ] Plane →L[ℝ] Plane => L (1, v))
      (LocalMaterialStreamHessian.spatialJacobian_eventuallyEq hVW).fderiv_eq
  have hMV : (fun y : Plane => materialVelocity V v (t, y)) =ᶠ[𝓝 x]
      fun y => materialVelocity W v (t, y) := by
    filter_upwards [(hVW.fderiv (𝕜 := ℝ)).comp_tendsto
      ((continuous_const.prodMk continuous_id).tendsto x)] with y hy
    exact congrArg (fun L : SpaceTime →L[ℝ] Plane => L (1, v)) hy
  rw [hmat]
  exact (MaterialStreamHessian.hasFDerivAt_spatial_materialVelocity hW t v x).congr_of_eventuallyEq hMV

/-- The ORIGINAL scalar's actual material Hessian is the isometric
one-form of the actual material Jacobian. The scalar gauge is retained. -/
theorem hessian_materialScalar {P : SpaceTime → ℝ} {V : SpaceTime → Plane}
    {I : Set ℝ} (hI : IsOpen I) {b : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (I ×ˢ Metric.ball b r))
    (hP : ∀ s ∈ I, ∀ y ∈ Metric.ball b r, ContDiffAt ℝ 3 P (s, y))
    (hstream : ∀ s ∈ I, ∀ y ∈ Metric.ball b r,
      perp (gradient (fun z : Plane => P (s, z)) y) = V (s, y))
    {t : ℝ} (ht : t ∈ I) (v : Plane) {x : Plane} (hx : x ∈ Metric.ball b r) :
    secondDerivative (materialScalar P t v) x = formMap.comp (materialJacobian V v (t, x)) := by
  have heq : fderiv ℝ (materialScalar P t v) =ᶠ[𝓝 x] fun y => formMap (materialVelocity V v (t, y)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    apply fderiv_materialScalar_of_stream ((hP t ht y hy).of_le (by norm_num))
      ((hV.contDiffAt ((hI.prod Metric.isOpen_ball).mem_nhds ⟨ht, hy⟩)).differentiableAt (by simp))
    filter_upwards [(hI.prod Metric.isOpen_ball).mem_nhds
      (show (t, y) ∈ I ×ˢ Metric.ball b r from ⟨ht, hy⟩)] with p hp
    exact hstream p.1 hp.1 p.2 hp.2
  exact ((formMap.hasFDerivAt.comp x (hasFDerivAt_spatial_materialVelocity_local hI hr hV ht v hx)).congr_of_eventuallyEq heq).fderiv

theorem norm_hessian_materialScalar {P : SpaceTime → ℝ} {V : SpaceTime → Plane}
    {I : Set ℝ} (hI : IsOpen I) {b : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (I ×ˢ Metric.ball b r))
    (hP : ∀ s ∈ I, ∀ y ∈ Metric.ball b r, ContDiffAt ℝ 3 P (s, y))
    (hstream : ∀ s ∈ I, ∀ y ∈ Metric.ball b r,
      perp (gradient (fun z : Plane => P (s, z)) y) = V (s, y))
    {t : ℝ} (ht : t ∈ I) (v : Plane) {x : Plane} (hx : x ∈ Metric.ball b r) :
    ‖secondDerivative (materialScalar P t v) x‖ = ‖materialJacobian V v (t, x)‖ := by
  rw [hessian_materialScalar hI hr hV hP hstream ht v hx, norm_formMap_comp]

/-- Actual local stream equality also fixes the true spatial Hessian
norm, with exact coefficient one and without choosing a scalar gauge. -/
theorem norm_secondDerivative_slice {P : SpaceTime → ℝ} {V : Plane → Plane}
    {t : ℝ} {s : Set Plane} (hs : IsOpen s)
    (hstream : ∀ y ∈ s, perp (gradient (fun z : Plane => P (t, z)) y) = V y)
    {x : Plane} (hx : x ∈ s) (hV : DifferentiableAt ℝ V x) :
    ‖secondDerivative (fun y : Plane => P (t, y)) x‖ = ‖fderiv ℝ V x‖ := by
  have heq : fderiv ℝ (fun y : Plane => P (t, y)) =ᶠ[𝓝 x] fun y => formMap (V y) := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact CenteredStreamRate.Dx_eq_formMap (P := P) (V := fun p => V p.2) (p := (t, y)) (hstream y hy)
  have hd : HasFDerivAt (fun y : Plane => formMap (V y)) (formMap.comp (fderiv ℝ V x)) x :=
    formMap.hasFDerivAt.comp x hV.hasFDerivAt
  change ‖fderiv ℝ (fderiv ℝ (fun y : Plane => P (t, y))) x‖ = _
  rw [heq.fderiv_eq, hd.fderiv, norm_formMap_comp]

/-- Changing the frozen material velocity uses the actual local spatial
Hessian. There is no derivative of the frozen vector and no global field. -/
theorem norm_materialJacobian_sub_le_local {V : SpaceTime → Plane}
    {I : Set ℝ} (hI : IsOpen I) {b : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (I ×ˢ Metric.ball b r))
    {t : ℝ} (ht : t ∈ I) (v b' : Plane) {x : Plane} (hx : x ∈ Metric.ball b r) :
    ‖materialJacobian V b' (t, x) - materialJacobian V v (t, x)‖ ≤
      ‖spatialHessian V (t, x)‖ * ‖b' - v‖ := by
  obtain ⟨J, s, W, hJ, htJ, _, _, _, hxJ, hW, heq⟩ :=
    LocalStreamExtension.exists_smooth_extension hI hr hV ht hx
  have hVW : V =ᶠ[𝓝 (t, x)] W := by
    filter_upwards [(hJ.prod Metric.isOpen_ball).mem_nhds
      (show (t, x) ∈ J ×ˢ Metric.ball b s from ⟨htJ, hxJ⟩)] with p hp
    exact (heq hp).symm
  have hD := LocalMaterialStreamHessian.spatialJacobian_eventuallyEq hVW
  have hmat (w : Plane) : materialJacobian V w (t, x) = materialJacobian W w (t, x) :=
    congrArg (fun L : SpaceTime →L[ℝ] Plane →L[ℝ] Plane => L (1, w)) hD.fderiv_eq
  have hHess : spatialHessian V (t, x) = spatialHessian W (t, x) :=
    (hD.comp_tendsto ((continuous_const.prodMk continuous_id).tendsto x)).fderiv_eq
  rw [hmat b', hmat v, hHess]
  exact MaterialStreamHessian.norm_materialJacobian_sub_le hW (t, x) v b'

/-- The literal total correction for the ORIGINAL local scalar has the
source temporal bound. The scalar Hessians are derived from actual field
jets, and the full Omega/2 term remains within the circulation bracket. -/
theorem actual_total_time_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : SpaceTime → ℝ} {V : SpaceTime → Plane} {I : Set ℝ} (hI : IsOpen I)
    {ε : ι → ℝ} {b : ι → ℝ → Plane} {θ Ω : ℝ → ℝ}
    {t Ω' ell r W₀ D₀ A B H E : ℝ} {c c' v : Plane} {W δ : ι → Plane} {y : Plane} (i : ι)
    (hell : 0 < ell) (hr : 0 < r) (hrl : r ≤ ell / 2)
    (hW₀ : 0 ≤ W₀) (hD₀ : 0 ≤ D₀) (hH0 : 0 ≤ H)
    (hθ : HasDerivAt θ (Ω t) t) (hΩ : HasDerivAt Ω Ω' t)
    (hb : ∀ j, HasDerivAt (b j) (c' + Ω t • perp (b j t - c) + W j + δ j) t)
    (hε : ∀ j, |ε j| = 1) (hsep : ∀ j, j ≠ i → ell ≤ ‖b i t - b j t‖)
    (hW : ∀ j, ‖W j‖ ≤ W₀) (hδ : ∀ j, ‖δ j‖ ≤ D₀)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (I ×ˢ Metric.ball (b i t) (2 * r)))
    (hP : ∀ s ∈ I, ∀ x ∈ Metric.ball (b i t) (2 * r), ContDiffAt ℝ 3 P (s, x))
    (hstream : ∀ s ∈ I, ∀ x ∈ Metric.ball (b i t) (2 * r),
      perp (gradient (fun z : Plane => P (s, z)) x) = V (s, x))
    (ht : t ∈ I)
    (hE : ‖c' + Ω t • perp (b i t - c) + W i + δ i - v‖ ≤ E)
    (hA : ∀ x : Plane, ‖x - b i t‖ < 2 * r → ‖spatialJacobian V (t, x)‖ ≤ A)
    (hB : ∀ x : Plane, ‖x - b i t‖ < 2 * r → ‖materialJacobian V v (t, x)‖ ≤ B)
    (hH : ∀ x : Plane, ‖x - b i t‖ < 2 * r → ‖spatialHessian V (t, x)‖ ≤ H)
    (hy : ‖y‖ < r) :
    HasDerivAt (fun s => totalCorrection ε b θ Ω P i s y)
      (clusterRate ε b θ i t W δ y + correctionRate P (b i t) (θ t) (ε i) Ω' (Ω t) t
        (c' + Ω t • perp (b i t - c) + W i + δ i) y) t ∧
      |clusterRate ε b θ i t W δ y + correctionRate P (b i t) (θ t) (ε i) Ω' (Ω t) t
        (c' + Ω t • perp (b i t - c) + W i + δ i) y| ≤
        ((4 * Fintype.card ι / ell ^ 3) * (W₀ + D₀) + B + E * H + |Ω t| * A + |Ω'| / 2) * ‖y‖ ^ 2 := by
  let bi' := c' + Ω t • perp (b i t - c) + W i + δ i
  have h2r : 0 < 2 * r := by positivity
  have hxball (x : Plane) (hx : ‖x - b i t‖ < 2 * r) : x ∈ Metric.ball (b i t) (2 * r) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hslice : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Plane => V (t, x)) (Metric.ball (b i t) (2 * r)) :=
    hV.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht, hx⟩)
  have hp (x : Plane) (hx : ‖x - b i t‖ < 2 * r) : ContDiffAt ℝ 2 (fun z => P (t, z)) x :=
    ((hP t ht x (hxball x hx)).comp x (contDiffAt_const.prodMk contDiffAt_id)).of_le (by norm_num)
  have hpH (x : Plane) (hx : ‖x - b i t‖ < 2 * r) :
      ‖secondDerivative (fun z => P (t, z)) x‖ ≤ A := by
    rw [norm_secondDerivative_slice Metric.isOpen_ball (hstream t ht) (hxball x hx)
      ((hslice.contDiffAt (Metric.isOpen_ball.mem_nhds (hxball x hx))).differentiableAt (by simp))]
    exact hA x hx
  have hm (x : Plane) (hx : ‖x - b i t‖ < 2 * r) : ContDiffAt ℝ 2 (materialScalar P t bi') x :=
    (((hP t ht x (hxball x hx)).fderiv_right (m := 2) (by norm_num)).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
  have hmH (x : Plane) (hx : ‖x - b i t‖ < 2 * r) : ‖secondDerivative (materialScalar P t bi') x‖ ≤ B + E * H := by
    rw [norm_hessian_materialScalar hI h2r hV hP hstream ht bi' (hxball x hx)]
    calc
      _ ≤ ‖materialJacobian V bi' (t, x) - materialJacobian V v (t, x)‖ + ‖materialJacobian V v (t, x)‖ :=
        by simpa only [sub_add_cancel] using norm_add_le (materialJacobian V bi' (t, x) - materialJacobian V v (t, x)) (materialJacobian V v (t, x))
      _ ≤ H * ‖bi' - v‖ + B := add_le_add
        ((norm_materialJacobian_sub_le_local hI h2r hV ht v bi' (hxball x hx)).trans
          (mul_le_mul_of_nonneg_right (hH x hx) (norm_nonneg _))) (hB x hx)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hE hH0]
  have hcenter : ‖b i t - b i t‖ < 2 * r := by simpa only [sub_self, norm_zero] using h2r
  have hfar : ‖b i t + rotation (Circle.exp (θ t)) y - b i t‖ < 2 * r := by
    rw [add_sub_cancel_left, LinearIsometryEquiv.norm_map]
    linarith
  simpa only [add_assoc] using AdaptedTotalTimeBounds.actual_total_time_bound i hell hr hrl hW₀ hD₀ hθ hΩ hb hε hsep hW hδ
    ((hP t ht _ (hxball _ hcenter)).of_le (by norm_num))
    ((hP t ht _ (hxball _ hfar)).differentiableAt (by norm_num)) hp hpH hm hmH hy

end EulerLean.Patch.ActualAdaptedTimeBounds
