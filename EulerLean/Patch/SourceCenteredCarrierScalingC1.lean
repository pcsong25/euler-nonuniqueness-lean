import EulerLean.Patch.SourceProbabilityMoments

/-!
# The SAME actual centered carriers in physical and normalized variables

Source (3.11), pp.23,33--35. Actual Top and one genuine finite physical
carrier derive BOTH weighted first rows and the true centroid identity
BEFORE the centered-carrier equivalence. The probability normalizer is
literally d^2*mu(d*y), divisor ONE. Both directions use genuine nonsingular
dilation of AE statements, retaining the SAME original density and centers.
No time, phase, circulation, current moment or support certificate is
redefined. This bridge is static and asserts no nonexit or quiet selection.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceCenteredCarrierScalingC1
open Set Filter MeasureTheory Euler CanonicalSpatialRescaling CorrectedEnergyStatic
open scoped ENNReal

theorem properties {d r:ℝ} (hd:0<d) {μ:Plane→ℝ} (hTop:MemLp μ ⊤ volume)
    {b:Plane} {R:ℝ}
    (hCarrier:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall b R→μ x=0):
    Integrable (fun x:Plane=>μ x • x) volume ∧
    Integrable (fun y:Plane=>density d 1 μ y • y) volume ∧
    center (density d 1 μ)=d⁻¹ • center μ ∧
    ((∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center μ) (d*r)→μ x=0) ↔
      ∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center (density d 1 μ)) r→density d 1 μ y=0):=by
  have hMom:=SourceProbabilityMoments.centroid hd hTop hCarrier
  refine ⟨hMom.1,hMom.2.1,hMom.2.2,?_⟩
  constructor
  · intro hPhysical
    have hh:=SourceProbabilityMoments.carrier hd hPhysical
    have hRadius:(d*r)/d=r:=by field_simp
    simpa only [hMom.2.2,hRadius] using hh
  · intro hNormalized
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume:Measure Plane) (inv_ne_zero hd.ne')).ae
      hNormalized] with x hx
    intro hout
    have hNot:d⁻¹ • x∉Metric.closedBall (center (density d 1 μ)) r:=by
      intro hin
      rw [Metric.mem_closedBall,dist_eq_norm,hMom.2.2,←smul_sub,norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hd).le] at hin
      have hh:=mul_le_mul_of_nonneg_left hin hd.le
      rw [←mul_assoc,mul_inv_cancel₀ hd.ne',one_mul] at hh
      exact hout (Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hh))
    have hz:=hx hNot
    change (d^2/1)*μ (d • (d⁻¹ • x))=0 at hz
    rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by positivity)

end EulerLean.Patch.SourceCenteredCarrierScalingC1
