/-
The actual source residual in the Q1/Q2 form of PDF87.
One explicit constant depends ONLY on the fixed spatial-gradient and
material-Jacobian bounds A,M, before the analytic radius, disk scale,
circulation and actual material/contour paths. The bounded phase on
rho<=1/4 and epsilon^2=1 are derived, not uniform-norm hypotheses.

The SAME genuine material residual and corrected state are supplied by
WienerMaterialResidualBound. Their true weighted summability precedes
collection into C*((Q1+eta^2)*Q2+eta^2*(Q1+eta^2)). No eta<=1 or second-order
smallness is required. The original material derivative is retained;
no forcing derivative, energy differential inequality or uniform analytic
continuation is assumed or asserted.
-/
import EulerLean.Patch.WienerMaterialResidualBound

noncomputable section
namespace EulerLean.Patch.WienerMaterialResidualTame
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier
open scoped Topology
local notation "E"=>Space ℤ

def boundConstant (A M:ℝ):ℝ:=
  1+2048*RadialNormalRemainder.phase 1^2*(1+16*DiskForcingCoefficients.boundConstant*A)^2+
    (4*RadialExteriorSeriesChange.boundConstant)*A*(1+16*DiskForcingCoefficients.boundConstant*A)+
    16*DiskForcingCoefficients.boundConstant*M

theorem one_le_boundConstant {A M:ℝ} (hA:0≤A) (hM:0≤M):1≤boundConstant A M:=by
  have hC:=DiskForcingCoefficients.boundConstant_pos.le
  have hE:=RadialExteriorSeriesChange.boundConstant_pos.le
  dsimp only [boundConstant]
  have hh:0≤2048*RadialNormalRemainder.phase 1^2*(1+16*DiskForcingCoefficients.boundConstant*A)^2+
    (4*RadialExteriorSeriesChange.boundConstant)*A*(1+16*DiskForcingCoefficients.boundConstant*A)+
    16*DiskForcingCoefficients.boundConstant*M:=by positivity
  linarith only [hh]

/-- Scalar collection reused by actual pointwise analytic-radius reconstruction. -/
theorem collect {ρ ε A M η Q₁ Q₂:ℝ} (hρ:ρ≤1/4) (hε:ε^2=1)
    (hA:0≤A) (hM:0≤M) (hQ₁:0≤Q₁) (hQ₂:0≤Q₂):
    2048*|ε| *RadialNormalRemainder.phase ρ^2*
        (Q₁+(16*DiskForcingCoefficients.boundConstant)*A*η^2)*
        (Q₂+(16*DiskForcingCoefficients.boundConstant)*A*η^2)+
      (4*RadialExteriorSeriesChange.boundConstant)*A*η^2*
        (Q₂+(16*DiskForcingCoefficients.boundConstant)*A*η^2)+
      (16*DiskForcingCoefficients.boundConstant)*η^4*M≤
      boundConstant A M*((Q₁+η^2)*Q₂+η^2*(Q₁+η^2)):=by
  have hC:=DiskForcingCoefficients.boundConstant_pos.le
  have hE:=RadialExteriorSeriesChange.boundConstant_pos.le
  have hAbs:|ε|=1:=by nlinarith only [sq_abs ε,hε,abs_nonneg ε]
  have hPhase:RadialNormalRemainder.phase ρ≤RadialNormalRemainder.phase 1:=by
    unfold RadialNormalRemainder.phase
    have he:Real.exp ρ≤Real.exp 1:=Real.exp_le_exp.mpr (by linarith)
    linarith only [he]
  have hPhase₂:RadialNormalRemainder.phase ρ^2≤RadialNormalRemainder.phase 1^2:=
    pow_le_pow_left₀ ((RadialNormalRemainder.phase_one_le ρ).trans' zero_le_one) hPhase 2
  let a:ℝ:=16*DiskForcingCoefficients.boundConstant*A
  let K:ℝ:=1+a
  let W:ℝ:=(Q₁+η^2)*(Q₂+η^2)
  have ha:0≤a:=by dsimp only [a]; positivity
  have hK:0≤K:=by dsimp only [K]; positivity
  have hW:0≤W:=mul_nonneg (add_nonneg hQ₁ (sq_nonneg η)) (add_nonneg hQ₂ (sq_nonneg η))
  have hShift (Q:ℝ) (hQ:0≤Q):Q+a*η^2≤K*(Q+η^2):=by
    have hh:=mul_nonneg ha hQ
    dsimp only [K]
    nlinarith only [hh,sq_nonneg η]
  have hProd:(Q₁+a*η^2)*(Q₂+a*η^2)≤K^2*W:=by
    have hh:=mul_le_mul (hShift Q₁ hQ₁) (hShift Q₂ hQ₂)
      (add_nonneg hQ₂ (mul_nonneg ha (sq_nonneg η)))
      (mul_nonneg hK (add_nonneg hQ₁ (sq_nonneg η)))
    exact hh.trans_eq (by dsimp only [W]; ring)
  have hSelf:2048*|ε| *RadialNormalRemainder.phase ρ^2*(Q₁+a*η^2)*(Q₂+a*η^2)≤
      (2048*RadialNormalRemainder.phase 1^2*K^2)*W:=by
    rw [hAbs]
    have hh:=mul_le_mul_of_nonneg_left hProd (by positivity : (0:ℝ)≤2048*RadialNormalRemainder.phase ρ^2)
    have hP:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hPhase₂ (by norm_num : (0:ℝ)≤2048)) (mul_nonneg (sq_nonneg K) hW)
    convert! hh.trans hP using 1 <;> ring
  have hExt:η^2*(Q₂+a*η^2)≤K*W:=by
    calc
      _ ≤ η^2*(K*(Q₂+η^2)):=mul_le_mul_of_nonneg_left (hShift Q₂ hQ₂) (sq_nonneg η)
      _ = K*(η^2*(Q₂+η^2)):=by ring
      _ ≤ K*W:=mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith only [hQ₁] : η^2≤Q₁+η^2) (by positivity)) hK
  have hExtScaled:=mul_le_mul_of_nonneg_left hExt
    (by positivity : (0:ℝ)≤4*RadialExteriorSeriesChange.boundConstant*A)
  have hTime:η^4≤W:=by
    have h12:=mul_nonneg hQ₁ hQ₂
    have h1:=mul_nonneg hQ₁ (sq_nonneg η)
    have h2:=mul_nonneg hQ₂ (sq_nonneg η)
    dsimp only [W]
    nlinarith only [h12,h1,h2]
  have hTimeScaled:=mul_le_mul_of_nonneg_left hTime
    (by positivity : (0:ℝ)≤16*DiskForcingCoefficients.boundConstant*M)
  have hConst:2048*RadialNormalRemainder.phase 1^2*K^2+
      4*RadialExteriorSeriesChange.boundConstant*A*K+16*DiskForcingCoefficients.boundConstant*M≤
      boundConstant A M:=by
    dsimp only [boundConstant,K,a]
    linarith
  calc
    _ ≤ (2048*RadialNormalRemainder.phase 1^2*K^2+
      4*RadialExteriorSeriesChange.boundConstant*A*K+16*DiskForcingCoefficients.boundConstant*M)*W:=by
      change 2048*|ε| *RadialNormalRemainder.phase ρ^2*(Q₁+a*η^2)*(Q₂+a*η^2)+
        4*RadialExteriorSeriesChange.boundConstant*A*η^2*(Q₂+a*η^2)+
        16*DiskForcingCoefficients.boundConstant*η^4*M≤_
      nlinarith only [hSelf,hExtScaled,hTimeScaled]
    _ ≤ boundConstant A M*W:=mul_le_mul_of_nonneg_right hConst hW
    _ = _:=by dsimp only [W]; ring

section Source
variable {ρ η T:ℝ} (hρ:0<ρ) (hρmax:ρ≤1/4) (hT:0≤T) (hη:0<η) {ε:ℝ} (hε:ε^2=1)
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
  MaterialDiskForcingTime.firstMoment μ τ=c (τ/η^2))


variable (hg2:∀s∈Ioo (0:ℝ) T,Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (g s) m‖))
variable {U:Set (ℝ×Plane)} (hU:IsOpen U)
variable (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
variable (hDiv:∀p∈U,PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
variable (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
variable {R A:ℝ} (hR:0<R) (hηR:η≤R/4)
variable (hTube:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.closedBall (0:Plane) R,
  (τ,MaterialDiskForcingTime.firstMoment μ τ+z)∈U)
variable (hA:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖fderiv ℝ (V τ) (MaterialDiskForcingTime.firstMoment μ τ+z)‖≤A)
variable (hA0:0≤A) {M:ℝ} (hM0:0≤M)
variable (hB:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖MaterialStreamHessian.materialJacobian (Function.uncurry V) (deriv (MaterialDiskForcingTime.firstMoment μ) τ)
    (τ,MaterialDiskForcingTime.firstMoment μ τ+z)‖≤M)
include hρmax hT hη hε hg hc hsmall hReal hHigh hPe hcPe he hCD hMoment hg2
include hU hV hDiv hCurl hR hηR hTube hA hA0 hM0 hB

theorem source_bound {s:ℝ} (hs:s∈Ioo (0:ℝ) T):
    let d:=fun m=>deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s
    let q:=WienerActualForcingCorrection.residual hρ.le η ε (V (η^2*s)) (c s) (g s)+inverse ε d
    let z:=CircularForcingCorrection.state ε (coefficients (weight ρ 1) (g s))
      (MaterialDiskForcingTime.forcing η V μ s)
    Summable (fun m=>weight ρ 1 m*‖q m‖) ∧
      wienerNorm ρ 1 q≤boundConstant A M*
        ((wienerNorm ρ 1 z+η^2)*wienerNorm ρ 2 z+η^2*(wienerNorm ρ 1 z+η^2)):=by
  dsimp only
  have hActual:=WienerMaterialResidualBound.source_bounds hρ hρmax hT hη hε hg hc hsmall hReal hHigh
    hPe hcPe he hCD hMoment hg2 hU hV hDiv hCurl hR hηR hTube hA (fun _=>M) hB hs
  refine ⟨hActual.1,hActual.2.2.1.trans ?_⟩
  exact collect hρmax hε hA0 hM0 (RegularLogRemainderDifference.wienerNorm_nonneg ρ 1 _) (RegularLogRemainderDifference.wienerNorm_nonneg ρ 2 _)

end Source

end EulerLean.Patch.WienerMaterialResidualTame
