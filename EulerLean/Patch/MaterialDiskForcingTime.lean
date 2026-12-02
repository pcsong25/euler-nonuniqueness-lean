/-
The disk forcing along the ORIGINAL material patch centroid, source PDF87.
The original weighted first-moment identity is retained with its genuine
integrability certificate. It identifies this forcing with the disk force
along the SAME selected coefficient path, at the actual physical clock.
The center equation, real high-mode chart and smooth compact physical
exterior derive C1 regularity of that original centroid; it is not an input.
The actual material Jacobian bound then gives the true weighted Fourier
forcing derivative estimate of order eta^4. No derivative along a separate
Galerkin center, endpoint jet, infinite Banach derivative, uniform lifespan
or completed deformation theorem is asserted.
-/
import EulerLean.Patch.MaterialCoefficientPatchRepresentation
import EulerLean.Patch.WienerCenterTimeRegularity
import EulerLean.Patch.DiskExteriorForcingTime

noncomputable section
namespace EulerLean.Patch.MaterialDiskForcingTime
open Set Filter MeasureTheory Euler WeightedWienerSpace
open scoped Topology
local notation "E" => Space ℤ
private local instance twoPiPositive:Fact (0<2*Real.pi):=⟨Real.two_pi_pos⟩

def firstMoment (μ:ℝ→Plane→ℝ) (t:ℝ):Plane:=∫x:Plane,μ t x • x

def forcing (η:ℝ) (V:ℝ→Plane→Plane) (μ:ℝ→Plane→ℝ):ℝ→ℤ→ℂ:=
  DiskExteriorForcingTime.coefficients η V (firstMoment μ)

theorem forcing_eq_selected {η T:ℝ} (hη:0<η) {μ:ℝ→Plane→ℝ} {c:ℝ→Plane}
    (hMoment:∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ τ x • x) volume ∧
      firstMoment μ τ=c (τ/η^2)) (V:ℝ→Plane→Plane) {s:ℝ} (hs:s∈Icc (0:ℝ) T):
    forcing η V μ s=fourierCoeff (fun θ:AddCircle (2*Real.pi)=>
      (DiskExteriorForcing.normal η (V (η^2*s)) (c s) θ:ℂ)) := by
  have ht:η^2*s∈Icc (0:ℝ) (η^2*T):=
    ⟨mul_nonneg (sq_nonneg η) hs.1,mul_le_mul_of_nonneg_left hs.2 (sq_nonneg η)⟩
  have hb:firstMoment μ (η^2*s)=c s:=by
    simpa only [mul_div_cancel_left₀ s (pow_ne_zero 2 hη.ne')] using (hMoment _ ht).2
  simp only [forcing,DiskExteriorForcingTime.coefficients,hb]

section Source
variable {ρ η T:ℝ} (hρ:0<ρ) (hT:0≤T) (hη:0<η)
variable {g:ℝ→E} {c:ℝ→Plane} {μ:ℝ→Plane→ℝ}
variable (hg:ContinuousOn g (Icc 0 T)) (hc:ContinuousOn c (Icc 0 T))
variable (hsmall:∀s∈Icc (0:ℝ) T,‖g s‖≤1/1024)
variable (hReal:∀s∈Icc (0:ℝ) T,WienerReality.reality (g s)=g s)
variable (hHigh:∀s∈Icc (0:ℝ) T,WienerProjections.low (g s)=0)
variable {Pe:ℝ×Plane→ℝ} (hPe:ContDiff ℝ (⊤:ℕ∞) Pe) (hcPe:HasCompactSupport Pe)
variable {V:ℝ→Plane→Plane}
variable (he:∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (2*η),
  StreamTestDerivatives.streamTest Pe (η^2*s,x)=V (η^2*s) x)
variable (hCD:∀s∈Ioo (0:ℝ) T,HasDerivAt c (η • RadialExteriorOperator.mean η (V (η^2*s)) (c s)
  (WienerAreaChartGeometry.radialCoefficients hρ.le (g s))) s)
variable (hMoment:∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ τ x • x) volume ∧
  firstMoment μ τ=c (τ/η^2))

include hρ hT hη hg hc hsmall hReal hHigh hPe hcPe he hCD hMoment

theorem firstMoment_contDiffOn:ContDiffOn ℝ 1 (firstMoment μ) (Ioo 0 (η^2*T)) := by
  have hC:=WienerCenterTimeRegularity.contDiffOn_original_center hρ hT hη hg hc hsmall hReal hHigh hPe hcPe he hCD
  exact hC.2.congr (fun τ hτ=>(hMoment τ (Ioo_subset_Icc_self hτ)).2)

theorem source_derivative_bound {U:Set (ℝ×Plane)} (hU:IsOpen U)
    (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hDiv:∀p∈U,PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
    (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    {R A σ:ℝ} (hR:0<R) (hηR:η≤R/4) (hσ:σ≤1/4)
    (hTube:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.closedBall (0:Plane) R,
      (τ,firstMoment μ τ+z)∈U)
    (hA:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
      ‖fderiv ℝ (V τ) (firstMoment μ τ+z)‖≤A)
    (B:ℝ→ℝ)
    (hB:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry V) (deriv (firstMoment μ) τ)
        (τ,firstMoment μ τ+z)‖≤B τ):
    ∀s∈Ioo (0:ℝ) T,
      (∀m:ℤ,DifferentiableAt ℝ (fun t=>forcing η V μ t m) s) ∧
      Summable (fun m:ℤ=>CircularMultiplier.weight σ 1 m*‖deriv (fun t=>forcing η V μ t m) s‖) ∧
      CircularMultiplier.wienerNorm σ 1 (fun m=>deriv (fun t=>forcing η V μ t m) s)≤
        (4*DiskForcingCoefficients.boundConstant)*η^4*B (η^2*s) := by
  have hb:=firstMoment_contDiffOn hρ hT hη hg hc hsmall hReal hHigh hPe hcPe he hCD hMoment
  intro s hs
  have ht:η^2*s∈Ioo (0:ℝ) (η^2*T):=
    ⟨mul_pos (sq_pos_of_pos hη) hs.1,mul_lt_mul_of_pos_left hs.2 (sq_pos_of_pos hη)⟩
  exact DiskExteriorForcingTime.source_derivative_bound isOpen_Ioo hb hU hV hDiv hCurl hR hη hηR hσ
    hTube ht hA (hB _ ht)

end Source
end EulerLean.Patch.MaterialDiskForcingTime
