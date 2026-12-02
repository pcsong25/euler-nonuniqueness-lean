import EulerLean.Foundation.ReciprocalCubeIntegral
import EulerLean.Patch.ExteriorMaterialRate

/-!
# Actual holomorphic representation of the frozen-direction material integral

Source PDF pp.31--32, the ALL-spatial-order ingredient of (4.5). The
original operator field is the literal integral of omega*D²K(x-y)[v-u(y)],
with v FIXED in space. The actual velocity splits on active sources as
u=K*omega+w. Existing genuine double-Fubini integrability supplies
omega*(K*omega); the actual nonself-relative bound supplies the remaining
weighted L1. No velocity peak estimate is introduced.

Dominated complex differentiation gives holomorphy of the literal
reciprocal-cube coefficient integral. Its actual real conjugation and
anti-linear operator image equals the ORIGINAL material integral only
AFTER genuine row integrability. Existing self antisymmetrization bounds
that actual field uniformly on the receiving ball, with the density
L-infinity VALUE absent. This provides a Cauchy-ready bound; analyticity
or a derivative norm is not an input.

This is fixed-time spatial calculus. No material time derivative,
transport law, prescribed observer jet or joint temporal smoothness is
asserted. The physical K retains its original normalization and sign.
-/

noncomputable section
namespace EulerLean.Patch.ExteriorMaterialAnalytic
open Set Filter MeasureTheory Euler KernelGradient KernelSecondOperator
open scoped Topology

def field (ω : Plane → ℝ) (v : Plane) (u : Plane → Plane) (x : Plane) : Plane →L[ℝ] Plane :=
  ∫ y, ExteriorMaterialRate.materialDensity ω x v u y

def coefficient (ω : Plane → ℝ) (v : Plane) (u : Plane → Plane) (x : Plane) : Plane :=
  ∫ y : Plane, (-2*Complex.I)*(ω y • (v-u y))/(x-y)^3

def conjugateOperator : Plane →L[ℝ] (Plane →L[ℝ] Plane) :=
  antiLinearMap.comp Complex.conjCLE.toContinuousLinearMap

theorem norm_conjugateOperator_apply (c : Plane) : ‖conjugateOperator c‖=‖c‖ := by
  simp only [conjugateOperator,ContinuousLinearMap.comp_apply,antiLinearMap_apply,norm_antiLinear]
  change ‖star c‖=‖c‖
  exact norm_star c

theorem integrable_weighted_velocity {ω : Plane → ℝ} {v : Plane} {u w : Plane → Plane} {B : ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume)
    (hw : AEStronglyMeasurable w volume)
    (hrel : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → ‖v-w y‖ ≤ B)
    (hfield : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → u y=canonicalVelocity ω y+w y) :
    Integrable (fun y : Plane => ω y • (v-u y)) volume := by
  have he : Integrable (fun y : Plane => ω y • (v-w y)) volume := by
    apply ((memLp_one_iff_integrable.mp h1).norm.const_mul B).mono'
      (h1.aestronglyMeasurable.smul (aestronglyMeasurable_const.sub hw))
    filter_upwards [hrel] with y hy
    change ‖ω y • (v-w y)‖ ≤ B*‖ω y‖
    by_cases hz : ω y=0
    · simp only [hz,zero_smul,norm_zero,mul_zero,le_refl]
    · rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (hy hz) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hs := (KernelMoment.canonical_self_centroid_cancellation h1 hTop).1
  apply (he.sub' hs).congr
  filter_upwards [hfield] with y hy
  by_cases hz : ω y=0
  · simp only [hz,zero_smul,sub_zero]
  · rw [hy hz,←smul_sub]
    congr 1
    abel

theorem holomorphic_representation {ω : Plane → ℝ} {v : Plane} {u w : Plane → Plane} {d B : ℝ} {x : Plane}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) (hw : AEStronglyMeasurable w volume) (hd : 0 < d)
    (hgap : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → d ≤ ‖x-y‖)
    (hrel : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → ‖v-w y‖ ≤ B)
    (hfield : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → u y=canonicalVelocity ω y+w y) :
    AnalyticOnNhd ℂ (coefficient ω v u) (Metric.ball x (d/2)) ∧
      ∀ z ∈ Metric.ball x (d/2),
        Integrable (ExteriorMaterialRate.materialDensity ω z v u) volume ∧
        field ω v u z=conjugateOperator (coefficient ω v u z) ∧
        ‖coefficient ω v u z‖ ≤ 16*B*(∫ y, ‖ω y‖)/d^3+48*(∫ y, ‖ω y‖)^2/d^4 := by
  let f (y : Plane) := (-2*Complex.I)*(ω y • (v-u y))
  have hf : Integrable f volume := (integrable_weighted_velocity h1 hTop hw hrel hfield).const_mul _
  have hfgap : ∀ᵐ y ∂(volume : Measure Plane), f y ≠ 0 → d ≤ ‖x-y‖ := by
    filter_upwards [hgap] with y hy hn
    apply hy
    intro hz
    exact hn (by simp [f,hz])
  have hNear (z : Plane) (hz : z ∈ Metric.ball x (d/2)) :
      ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → d/2 ≤ ‖z-y‖ := by
    have hz' : ‖x-z‖ < d/2 := by
      simpa only [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hz
    filter_upwards [hgap] with y hy hn
    linarith [norm_sub_le_norm_sub_add_norm_sub x z y,hy hn]
  refine ⟨ReciprocalCubeIntegral.analyticOnNhd_ball hf aemeasurable_id hd hfgap,?_⟩
  intro z hz
  have hnear := hNear z hz
  have hProxy : ∀ᵐ y ∂(volume : Measure Plane), f y ≠ 0 → d/2 ≤ ‖z-y‖ := by
    filter_upwards [hnear] with y hy hn
    exact hy (fun he => hn (by simp [f,he]))
  have hi := (ReciprocalCubeIntegral.hasDerivAt_integral hf aemeasurable_id (half_pos hd) hProxy).1
  change Integrable (fun y : Plane => f y/(z-y)^3) volume at hi
  have hRow : (fun y => conjugateOperator (f y/(z-y)^3)) =ᵐ[volume]
      ExteriorMaterialRate.materialDensity ω z v u := by
    filter_upwards [hnear] with y hy
    by_cases he : ω y=0
    · ext a
      simp [f,he,ExteriorMaterialRate.materialDensity]
    · rw [ExteriorMaterialRate.materialDensity,KernelSecondDifference.fderiv_fderiv_kernel
        (norm_pos_iff.mp ((half_pos hd).trans_le (hy he)))]
      ext a
      simp [conjugateOperator,f,secondOperator_apply,antiLinear_apply,Complex.real_smul]
      norm_num only [map_ofNat]
      ring
  have hI := (conjugateOperator.integrable_comp hi).congr hRow
  have hRep : field ω v u z=conjugateOperator (coefficient ω v u z) := by
    rw [field,←integral_congr_ae hRow,conjugateOperator.integral_comp_comm hi]
    rfl
  have hBound := (ExteriorMaterialRate.material_split_bound h1 hTop hw (half_pos hd) hnear hrel hfield).2.2
  refine ⟨hI,hRep,?_⟩
  rw [←norm_conjugateOperator_apply,hRep.symm]
  exact hBound.trans_eq (by field_simp; ring)

end EulerLean.Patch.ExteriorMaterialAnalytic
