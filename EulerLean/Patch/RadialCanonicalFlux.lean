/-
Actual mass/centroid boundary flux cancellation for a canonical radial
patch. Its literal pi^-1 domain density has genuine L1/top membership
and a proved compact carrier. The actual C1 log potential gives the
canonical velocity at EVERY boundary point. True singular self-centroid
integrability/cancellation precedes conversion of the domain integral.
Closed-stream FTC/Green then gives zero mass and first-moment flux,
with arbitrary real circulation epsilon and the original K normalization.
No differentiable canonical velocity, flux/tangency oracle or transport
equation is assumed. The exterior and mean-subtraction application remains
separate.
-/
import EulerLean.Patch.RadialStreamFlux
import EulerLean.Patch.LogPotentialGradient

noncomputable section
namespace EulerLean.Patch.RadialCanonicalFlux
open Set Filter Metric MeasureTheory Euler
open scoped Topology ENNReal

def velocity (ε : ℝ) (R : ℝ → ℝ) : Plane → Plane :=
  canonicalVelocity (fun y => ε*RadialAreaCentroid.density R y)
def stream (ε : ℝ) (R : ℝ → ℝ) : Plane → ℝ :=
  LogPotentialGradient.potential (fun y => ε*RadialAreaCentroid.density R y)
def flux (ε : ℝ) (R : ℝ → ℝ) (θ : ℝ) : ℝ :=
  inner ℝ (velocity ε R (RadialDomain.contour R θ)) (-perp (deriv (RadialDomain.contour R) θ))

theorem integrable_row (ε : ℝ) {R : ℝ → ℝ} (hR : Continuous R) (x : Plane) :
    Integrable (fun y:Plane => (ε*RadialAreaCentroid.density R y) • kernel (x-y)) volume :=
  integrable_vorticity_smul_kernel ((RadialExteriorOperator.memLp_density hR 1).const_mul ε)
    ((RadialExteriorOperator.memLp_density hR 3).const_mul ε) x

theorem stream_properties (ε : ℝ) {R : ℝ → ℝ} (hR : Continuous R) :
    ContDiff ℝ 1 (stream ε R) ∧ ∀ x,perp (gradient (stream ε R) x)=velocity ε R x := by
  have h1 := (RadialExteriorOperator.memLp_density hR 1).const_mul ε
  have hTop := (RadialExteriorOperator.memLp_density hR ⊤).const_mul ε
  obtain ⟨M,hM⟩ := RadialDomain.domain_subset_closedBall hR
  have hs : ∀ᵐ y∂(volume:Measure Plane),y∉closedBall (0:Plane) M → ε*RadialAreaCentroid.density R y=0 := by
    filter_upwards [] with y
    intro hy
    have hd : y∉RadialDomain.domain R := fun h => hy (hM h)
    simp only [RadialAreaCentroid.density,indicator_of_notMem hd,mul_zero]
  exact ⟨LogPotentialGradient.contDiff_one_potential h1 hTop hs,
    LogPotentialGradient.perp_gradient_potential h1 hTop hs⟩

theorem domain_integral_zero (ε : ℝ) {R : ℝ → ℝ} (hR : Continuous R) :
    IntegrableOn (velocity ε R) (RadialDomain.domain R) volume ∧
      Integrable (fun y:Plane => RadialAreaCentroid.density R y • velocity ε R y) volume ∧
      (∫ y in RadialDomain.domain R,velocity ε R y)=0 := by
  let μ := RadialAreaCentroid.density R
  have h1 := RadialExteriorOperator.memLp_density hR 1
  have hTop := RadialExteriorOperator.memLp_density hR ⊤
  have hk := KernelMoment.canonical_self_centroid_cancellation h1 hTop
  have hc : Continuous (velocity ε R) := continuous_canonicalVelocity_of_memLp_one_top (h1.const_mul ε) (hTop.const_mul ε)
  have hI := RadialDomain.integrableOn_domain hR hc
  have hlin (y : Plane) : velocity ε R y=ε • canonicalVelocity μ y := by
    simp only [velocity,canonicalVelocity,mul_smul,integral_smul,μ]
  have hp (y : Plane) : μ y • velocity ε R y=ε • (μ y • canonicalVelocity μ y) := by
    rw [hlin,smul_comm]
  have hAvg : Integrable (fun y:Plane => μ y • velocity ε R y) volume := by
    exact (hk.1.smul ε).congr (Eventually.of_forall (fun y => (hp y).symm))
  have hz : (∫ y:Plane,μ y • velocity ε R y)=0 := by
    simp_rw [hp]
    rw [integral_smul,hk.2,smul_zero]
  have he : (fun y:Plane => μ y • velocity ε R y)=
      (RadialDomain.domain R).indicator (fun y => Real.pi⁻¹ • velocity ε R y) := by
    funext y
    by_cases hy:y∈RadialDomain.domain R <;> simp [μ,RadialAreaCentroid.density,hy]
  rw [he,integral_indicator (RadialDomain.measurableSet_domain hR),integral_smul] at hz
  have hz' := (smul_eq_zero.mp hz).resolve_left (inv_ne_zero Real.pi_ne_zero)
  exact ⟨hI,hAvg,hz'⟩

theorem boundary_cancellations (ε : ℝ) {R : ℝ → ℝ} (hR : ContDiff ℝ 1 R)
    (hp : ∀ θ,0<R θ) (hc : R Real.pi=R (-Real.pi)) :
    IntervalIntegrable (flux ε R) volume (-Real.pi) Real.pi ∧
      (∫ θ in -Real.pi..Real.pi,flux ε R θ)=0 ∧
      IntervalIntegrable (fun θ => flux ε R θ • RadialDomain.contour R θ) volume (-Real.pi) Real.pi ∧
      (∫ θ in -Real.pi..Real.pi,flux ε R θ • RadialDomain.contour R θ)=0 := by
  have hP := stream_properties ε hR.continuous
  have hF := RadialStreamFlux.radial_flux_identities hP.1 hR hp hc
  have he : RadialStreamFlux.flux (stream ε R) (RadialDomain.contour R)=flux ε R := by
    funext θ
    rw [RadialStreamFlux.flux,hP.2]
    rfl
  rw [he] at hF
  have hdom : (∫ y in RadialDomain.domain R,perp (gradient (stream ε R) y))=0 := by
    simp_rw [hP.2]
    exact (domain_integral_zero ε hR.continuous).2.2
  exact ⟨hF.1,hF.2.1,hF.2.2.1,hF.2.2.2.2.trans hdom⟩

end EulerLean.Patch.RadialCanonicalFlux
