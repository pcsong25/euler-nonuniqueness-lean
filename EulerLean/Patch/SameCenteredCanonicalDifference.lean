import EulerLean.Patch.SameCenteredKernelDifference
import EulerLean.Patch.RadialPhysicalKernelIntegral
import EulerLean.Euler.OffSourceKernelSecondDerivative

/-!
# Actual same-centered physical patch velocity differences, source (3.18)

The two sources are the literal a^(-2)-scaled radial probability densities
from the SAME small REAL high-mode Wiener chart. Their actual unit mass
and zero centered first moment drive the already proved affine kernel
cancellation. No velocity difference or Taylor remainder bound is an input.

Both original physical and core kernel rows are genuinely L1 BEFORE the
true planar affine Jacobian identifies the original canonical velocities.
The single integrable signed difference of the core densities has a true
positive ACTIVE source gap when |x-b|>=4a. Primary dominated convolution
calculus then gives the actual first and FULL second Frechet derivatives
of that same original velocity difference. Each directional weighted row
is integrable before it is split into its two individually integrable rows.
Actual operator-norm bounds follow from all real directions, not assigned
coordinate jets. Arbitrary real circulation multiplies the physical source
itself and retains its absolute value, including zero circulation.

The explicit constants for orders0,1,2 are4224,4224,8448, with respective
powers a^2/|x-b|^(3,4,5) times the actual chart distance. K has NO1/(2pi)
factor. No global PV-gradient formula, omission of the origin Dirac term,
dynamic proportional shape estimate, uniform analytic lifetime or complete
Lemma3.4 is claimed; this is the genuine static off-patch comparison.
-/

noncomputable section
namespace EulerLean.Patch.SameCenteredCanonicalDifference
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerAreaChart
open scoped Topology
local notation "E" => Space ℤ

theorem bounds {ρ a : ℝ} (hρ : 0 ≤ ρ) (ha : 0 < a) (b x : Plane)
    (hfar : 4*a ≤ ‖x-b‖) (g h : E) (hg : ‖g‖ ≤ 1/64) (hh : ‖h‖ ≤ 1/64)
    (hgHigh : WienerProjections.low g=0) (hgReal : WienerReality.reality g=g)
    (hhHigh : WienerProjections.low h=0) (hhReal : WienerReality.reality h=h) :
    let R := WienerRadialChart.radius hρ (coordinate hρ g)
    let S := WienerRadialChart.radius hρ (coordinate hρ h)
    let u : Plane → Plane := fun z =>
      canonicalVelocity (TranslatedRadialDensityPath.density a b R) z-
        canonicalVelocity (TranslatedRadialDensityPath.density a b S) z
    DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (fderiv ℝ u) x ∧
    ‖u x‖ ≤ (4224*a^2/‖x-b‖^3)*‖g-h‖ ∧
    ‖fderiv ℝ u x‖ ≤ (4224*a^2/‖x-b‖^4)*‖g-h‖ ∧
    ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ (8448*a^2/‖x-b‖^5)*‖g-h‖ := by
  let R := WienerRadialChart.radius hρ (coordinate hρ g)
  let S := WienerRadialChart.radius hρ (coordinate hρ h)
  let w : Plane → ℝ := fun y => RadialAreaCentroid.density R y-RadialAreaCentroid.density S y
  let F : Plane → Plane := fun z => ∫ y:Plane, w y • kernel (z-(b+a • y))
  have hR : Continuous R := (WienerAreaChartGeometry.contDiff_one_radius hρ g).continuous
  have hS : Continuous S := (WienerAreaChartGeometry.contDiff_one_radius hρ h).continuous
  have hw : Integrable w volume :=
    (memLp_one_iff_integrable.mp (RadialExteriorOperator.memLp_density hR 1)).sub
      (memLp_one_iff_integrable.mp (RadialExteriorOperator.memLp_density hS 1))
  have hp : AEMeasurable (fun y:Plane => b+a • y) volume :=
    (continuous_const.add (continuous_id.const_smul a)).measurable.aemeasurable
  have hD : 0 < ‖x-b‖ := (by positivity : 0<4*a).trans_le hfar
  have hgap : ∀ᵐ y:Plane, w y ≠ 0 → ‖x-b‖/2 ≤ ‖x-(b+a • y)‖ := by
    apply Eventually.of_forall
    intro y hn
    have hy : y ∈ Metric.closedBall (0:Plane) 2 := by
      by_contra hy
      have hzG := RadialPatchMeanContinuity.density_zero_outside
        (fun θ => (WienerRadiusGeometry.radius_bounds hρ g hg θ).2) hy
      have hzH := RadialPatchMeanContinuity.density_zero_outside
        (fun θ => (WienerRadiusGeometry.radius_bounds hρ h hh θ).2) hy
      exact hn (by simp only [w,R,S,hzG,hzH,sub_self])
    have hy2 : ‖y‖ ≤ 2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hy
    have hdisp : ‖a • y‖ ≤ ‖x-b‖/2 := by
      rw [norm_smul,Real.norm_of_nonneg ha.le]
      nlinarith
    simpa only [sub_add_eq_sub_sub] using
      (KernelReciprocalTaylor.half_distance_lower hD rfl hdisp).2.2
  have hsplit (q:Plane→Plane)
      (hG:Integrable (fun y:Plane=>RadialAreaCentroid.density R y • q y) volume)
      (hH:Integrable (fun y:Plane=>RadialAreaCentroid.density S y • q y) volume) :
      (∫y:Plane,w y • q y)=
        (∫y:Plane,RadialAreaCentroid.density R y • q y)-
          ∫y:Plane,RadialAreaCentroid.density S y • q y := by
    simp_rw [w,sub_smul]
    exact integral_sub hG hH
  have he : (fun z:Plane=>canonicalVelocity (TranslatedRadialDensityPath.density a b R) z-
        canonicalVelocity (TranslatedRadialDensityPath.density a b S) z)=F := by
    funext z
    have hG := RadialPhysicalKernelIntegral.canonical_eq_core ha hR b z
    have hH := RadialPhysicalKernelIntegral.canonical_eq_core ha hS b z
    rw [hG.2.2,hH.2.2]
    exact (hsplit (fun y=>kernel (z-b-a • y)) hG.2.1 hH.2.1).symm.trans
      (by simp only [F,sub_add_eq_sub_sub])
  dsimp only
  rw [he]
  have hfirst := OffSourceKernelIntegral.hasFDerivAt hw hp (half_pos hD) hgap
  have hsecond := OffSourceKernelSecondDerivative.hasFDerivAt_fderiv hw hp (half_pos hD) hgap
  refine ⟨hfirst.2.2.differentiableAt,hsecond.2.differentiableAt,?_,?_,?_⟩
  · have hb := SameCenteredKernelDifference.kernel_difference hρ ha hfar g h hg hh hgHigh hgReal hhHigh hhReal
    rw [congrFun he x]
    change ‖∫y:Plane,w y • kernel (x-(b+a • y))‖ ≤ _
    simp_rw [sub_add_eq_sub_sub]
    rw [hsplit _ hb.1 hb.2.1]
    exact hb.2.2
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hd := OffSourceKernelIntegral.directional hw hp (half_pos hD) hgap v
    have hb := SameCenteredKernelDifference.gradient_apply_difference hρ ha hfar g h hg hh hgHigh hgReal hhHigh hhReal v
    change ‖fderiv ℝ F x v‖ ≤ _
    rw [hd.2]
    simp_rw [sub_add_eq_sub_sub]
    rw [hsplit _ hb.1 hb.2.1]
    exact hb.2.2.trans_eq (by ring)
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    have hd := OffSourceKernelSecondDerivative.second_directional hw hp (half_pos hD) hgap v z
    have hb := SameCenteredKernelDifference.secondKernel_difference hρ ha hfar g h hg hh hgHigh hgReal hhHigh hhReal v z
    change ‖fderiv ℝ (fderiv ℝ F) x v z‖ ≤ _
    rw [hd.2]
    simp_rw [sub_add_eq_sub_sub]
    rw [hsplit _ hb.1 hb.2.1]
    exact hb.2.2.trans_eq (by ring)

theorem circulation_bounds {ρ a : ℝ} (hρ : 0 ≤ ρ) (ha : 0 < a) (Γ:ℝ) (b x : Plane)
    (hfar : 4*a ≤ ‖x-b‖) (g h : E) (hg : ‖g‖ ≤ 1/64) (hh : ‖h‖ ≤ 1/64)
    (hgHigh : WienerProjections.low g=0) (hgReal : WienerReality.reality g=g)
    (hhHigh : WienerProjections.low h=0) (hhReal : WienerReality.reality h=h) :
    let R := WienerRadialChart.radius hρ (coordinate hρ g)
    let S := WienerRadialChart.radius hρ (coordinate hρ h)
    let u : Plane → Plane := fun z =>
      canonicalVelocity (fun y=>Γ*TranslatedRadialDensityPath.density a b R y) z-
        canonicalVelocity (fun y=>Γ*TranslatedRadialDensityPath.density a b S y) z
    DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (fderiv ℝ u) x ∧
    ‖u x‖ ≤ |Γ| *(4224*a^2/‖x-b‖^3)*‖g-h‖ ∧
    ‖fderiv ℝ u x‖ ≤ |Γ| *(4224*a^2/‖x-b‖^4)*‖g-h‖ ∧
    ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ |Γ| *(8448*a^2/‖x-b‖^5)*‖g-h‖ := by
  let R := WienerRadialChart.radius hρ (coordinate hρ g)
  let S := WienerRadialChart.radius hρ (coordinate hρ h)
  let v : Plane→Plane := fun z=>canonicalVelocity (TranslatedRadialDensityPath.density a b R) z-
    canonicalVelocity (TranslatedRadialDensityPath.density a b S) z
  have hb:=bounds hρ ha b x hfar g h hg hh hgHigh hgReal hhHigh hhReal
  change DifferentiableAt ℝ v x ∧ DifferentiableAt ℝ (fderiv ℝ v) x ∧
    ‖v x‖≤_ ∧ ‖fderiv ℝ v x‖≤_ ∧ ‖fderiv ℝ (fderiv ℝ v) x‖≤_ at hb
  have he:(fun z:Plane=>canonicalVelocity (fun y=>Γ*TranslatedRadialDensityPath.density a b R y) z-
        canonicalVelocity (fun y=>Γ*TranslatedRadialDensityPath.density a b S y) z)=Γ • v:=by
    funext z
    simp only [canonicalVelocity,mul_smul,integral_smul,Pi.smul_apply,v,smul_sub]
  dsimp only
  rw [he]
  refine ⟨hb.1.const_smul Γ,?_,?_,?_,?_⟩
  · rw [fderiv_const_smul_field]
    exact hb.2.1.const_smul Γ
  · have hs:=mul_le_mul_of_nonneg_left hb.2.2.1 (abs_nonneg Γ)
    rw [congrFun he x]
    simpa only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_assoc] using hs
  · rw [fderiv_const_smul_field]
    have hs:=mul_le_mul_of_nonneg_left hb.2.2.2.1 (abs_nonneg Γ)
    simpa only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_assoc] using hs
  · rw [fderiv_const_smul_field,fderiv_const_smul_field]
    have hs:=mul_le_mul_of_nonneg_left hb.2.2.2.2 (abs_nonneg Γ)
    exact (ContinuousLinearMap.opNorm_smul_le Γ (fderiv ℝ (fderiv ℝ v) x)).trans
      (by simpa only [Real.norm_eq_abs,mul_assoc] using hs)

end EulerLean.Patch.SameCenteredCanonicalDifference
