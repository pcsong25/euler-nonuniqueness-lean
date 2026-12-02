import EulerLean.Patch.WienerPhysicalCentroid
import EulerLean.Vortex.PointVortex

/-!
# The literal physical radial probability density and its K integral

The physical density is genuinely a^(-2) times the pi^(-1) radial-domain
indicator at (z-b)/a. For EVERY observation point, its original canonical
kernel row and the actual radius-a core kernel row are first proved L1.
Actual finite-Lp source classes and positive kernel homogeneity give these
integrabilities, even when the observation lies inside the patch.

Only afterward do translation invariance and the genuine TWO-dimensional
Lebesgue dilation cancel the physical density Jacobian. The resulting
identity is exact, with no extra a or 2pi factor. It therefore identifies
the actual physical canonical velocity with the same off-source core
integral used in the derivative estimates. No global kernel continuity,
smooth source, assumed convolution identity or desired derivative is used.
-/

noncomputable section
namespace EulerLean.Patch.RadialPhysicalKernelIntegral
open Set Filter MeasureTheory Euler

theorem canonical_eq_core {a:ℝ} (ha:0<a) {R:ℝ→ℝ} (hR:Continuous R)
    (b x:Plane):
    Integrable (fun z:Plane=>TranslatedRadialDensityPath.density a b R z • kernel (x-z)) volume ∧
    Integrable (fun y:Plane=>RadialAreaCentroid.density R y • kernel (x-b-a • y)) volume ∧
    canonicalVelocity (TranslatedRadialDensityPath.density a b R) x=
      ∫y:Plane,RadialAreaCentroid.density R y • kernel (x-b-a • y) := by
  have hMP:MeasurePreserving (fun z:Plane=>z-b) volume volume:=by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume:Measure Plane) (-b)
  have hPhys (p:ENNReal):MemLp (TranslatedRadialDensityPath.density a b R) p volume:=
    (SpatialLpScaling.memLp_density (inv_pos.mpr ha) 1
      (RadialExteriorOperator.memLp_density hR p)).comp_measurePreserving hMP
  have hI:=integrable_vorticity_smul_kernel (hPhys 1) (hPhys 3) x
  have hScaled:=integrable_vorticity_smul_kernel
    (RadialExteriorOperator.memLp_density hR 1) (RadialExteriorOperator.memLp_density hR 3)
    (a⁻¹ • (x-b))
  have hK (y:Plane):kernel (x-b-a • y)=a⁻¹ • kernel (a⁻¹ • (x-b)-y):=by
    have he:a • (a⁻¹ • (x-b)-y)=x-b-a • y:=by
      rw [smul_sub,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    rw [←he]
    simpa only [Complex.real_smul] using Vortex.kernel_real_dilation a (a⁻¹ • (x-b)-y)
  have hJ:Integrable (fun y:Plane=>RadialAreaCentroid.density R y • kernel (x-b-a • y)) volume:=by
    apply (hScaled.smul a⁻¹).congr
    exact Eventually.of_forall (fun y=>by
      simp only [Pi.smul_apply]
      rw [hK]
      module)
  refine ⟨hI,hJ,?_⟩
  let F:Plane→Plane:=fun z=>kernel (x-z)
  let H:Plane→Plane:=fun y=>RadialAreaCentroid.density R y • F (b+a • y)
  have hs:(∫z:Plane,RadialAreaCentroid.density R (a⁻¹ • z) • F (b+z))=
      (a⁻¹^2)⁻¹ • ∫y:Plane,H y:=by
    have hh:=(volume:Measure Plane).integral_comp_smul_of_nonneg H a⁻¹ (hR:=(inv_pos.mpr ha).le)
    simpa only [Complex.finrank_real_complex,H,smul_smul,mul_inv_cancel₀ ha.ne',one_smul] using hh
  change (∫z:Plane,TranslatedRadialDensityPath.density a b R z • F z)=_
  calc
    _ = ∫z:Plane,TranslatedRadialDensityPath.density a b R (b+z) • F (b+z):=
      (integral_add_left_eq_self _ b).symm
    _ = ∫z:Plane,(a⁻¹^2) • (RadialAreaCentroid.density R (a⁻¹ • z) • F (b+z)):=by
      apply integral_congr_ae
      exact Eventually.of_forall (fun z=>by
        simp only [TranslatedRadialDensityPath.density_eq,add_sub_cancel_left,mul_smul])
    _ = (a⁻¹^2) • ((a⁻¹^2)⁻¹ • ∫y:Plane,H y):=by rw [integral_smul,hs]
    _ = ∫y:Plane,H y:=by
      rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 (inv_ne_zero ha.ne')),one_smul]
    _ = _:=by simp only [H,F,sub_add_eq_sub_sub]

end EulerLean.Patch.RadialPhysicalKernelIntegral
