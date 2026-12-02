/-
The ACTUAL disk value in the finite exterior operator, source PDF85/87.
The SAME chosen chart at zero is proved to be the zero radial graph.
Its actual area-normal expression is exactly DiskExteriorForcing.normal,
with the phase on BOTH field and mean, and the finite complete-space
operator is the literal symmetric high-band lift of those Fourier integrals.

Local harmonic source bounds supply its genuine cutoff-independent O(eta^2)
norm. Subtraction defines the actual graph-dependent exterior change,
which vanishes at zero, and gives the exact diagonal/self/change/disk
coefficient split. This identity does NOT supply the still-required
cutoff-independent tame norm bound for that exterior change or the
uniform-in-eta analytic evolution.
-/
import EulerLean.Patch.DiskExteriorForcingTime
import EulerLean.Patch.WienerGalerkinDiskState
import EulerLean.Patch.WienerCoupledGalerkinBounds

noncomputable section
namespace EulerLean.Patch.WienerDiskForcingIdentity
open Set Filter MeasureTheory Metric Euler CircularMultiplier WeightedWienerSpace
open WienerFiniteHighBand WienerCoupledGalerkin FourierReconstruction
private local instance twoPiPositive:Fact (0<2*Real.pi):=⟨Real.two_pi_pos⟩
local notation "𝕋"=>AddCircle (2*Real.pi)
local notation "E"=>Space ℤ

theorem areaNormal_zero (η:ℝ) (V:Plane→Plane) (b:Plane) (θ:𝕋):
    RadialExteriorOperator.areaNormal η V b (0:ℤ→ℂ) θ=DiskExteriorForcing.normal η V b θ := by
  have hz:reconstruct (0:ℤ→ℂ)=0:=by
    unfold reconstruct
    simp only [Pi.zero_apply,zero_smul,tsum_zero]
  have hd:FourierAngularDerivative.derivativeCoefficients (0:ℤ→ℂ)=0:=by
    funext m
    simp only [FourierAngularDerivative.derivativeCoefficients,Pi.zero_apply,mul_zero]
  simp only [RadialExteriorOperator.areaNormal,RadialExteriorOperator.radius,
    RadialExteriorOperator.slope,hz,hd,ContinuousMap.coe_mk,ContinuousMap.zero_apply,
    Complex.zero_re,add_zero,one_mul,zero_mul,sub_zero,RadialExteriorOperator.deRotated,
    RadialExteriorOperator.boundary,RadialExteriorOperator.mean,one_smul,DiskExteriorMean.profile_zero]
  have hden:RadialAreaCentroid.density (fun _=>1)=DiskDensity.density 1:=by
    simpa only [DiskExteriorMean.profile_zero] using DiskExteriorMean.density_zero
  rw [hden]
  rfl

theorem exteriorField_zero {ρ:ℝ} (hρ:0≤ρ) (η:ℝ) (V:Plane→Plane) (N:ℕ) (b:Plane):
    exteriorField hρ η V N b (0:E)=DiskExteriorForcingTime.finiteState ρ N
      (fourierCoeff (fun θ:𝕋=>(DiskExteriorForcing.normal η V b θ:ℂ))) := by
  apply WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 1)
  rw [coefficients_exteriorField,DiskExteriorForcingTime.coefficients_finiteState,
    exteriorCoefficients,WienerGalerkinDiskState.graph_zero hρ N]
  congr 1
  congr 1
  funext θ
  rw [areaNormal_zero]

theorem norm_exteriorField_zero {ρ:ℝ} (hρ0:0≤ρ) (hρ:ρ≤1/4)
    {S:Set Plane} (hS:IsOpen S) {V:Plane→Plane} (hV:DifferentiableOn ℝ V S)
    (hdiv:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {R A η:ℝ} (hR:0<R) {b:Plane} (hball:closedBall b R⊆S)
    (hA:∀x∈sphere b R,‖fderiv ℝ V x‖≤A) (hη:0<η) (hηR:η≤R/4) (N:ℕ):
    ‖exteriorField hρ0 η V N b (0:E)‖≤(4*DiskForcingCoefficients.boundConstant)*A*η^2 := by
  have hh:=DiskExteriorForcing.forcing_properties hS hV hdiv hcurl hR hball hA hη hηR hρ
  rw [exteriorField_zero]
  exact (DiskExteriorForcingTime.norm_finiteState_le ρ N hh.1).trans hh.2.1

def exteriorChange {ρ:ℝ} (hρ:0≤ρ) (η:ℝ) (V:Plane→Plane) (N:ℕ) (b:Plane) (g:E):E:=
  exteriorField hρ η V N b g-exteriorField hρ η V N b (0:E)

theorem exteriorChange_zero {ρ:ℝ} (hρ:0≤ρ) (η:ℝ) (V:Plane→Plane) (N:ℕ) (b:Plane):
    exteriorChange hρ η V N b (0:E)=0:=sub_self _

theorem residual_split {ρ:ℝ} (hρ:0≤ρ) (η ε:ℝ) (V:Plane→Plane) (N:ℕ) (b:Plane) (g:E):
    coefficients (weight ρ 1) (shapeField hρ η ε V N b g)-
      diagonal ε (coefficients (weight ρ 1) (projection N g))=
      truncate N (ChartAreaNormalRemainder.reducedCoefficients hρ ε (projection N g))+
        coefficients (weight ρ 1) (exteriorChange hρ η V N b g)+
        truncate N (fourierCoeff (fun θ:𝕋=>(DiskExteriorForcing.normal η V b θ:ℂ))) := by
  rw [WienerCoupledGalerkinBounds.residual_eq]
  rw [exteriorChange,WienerTimeFourierLimit.coefficients_sub,coefficients_exteriorField,
    exteriorField_zero,DiskExteriorForcingTime.coefficients_finiteState]
  funext m
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

end EulerLean.Patch.WienerDiskForcingIdentity
