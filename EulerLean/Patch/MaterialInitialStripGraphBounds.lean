/-
Actual original graph deformation through the INITIAL FULL strip,
source PDF87. The source initial-strip bootstrap is applied to the SAME
original coefficient path, without an initial analytic gap or order2
membership. Genuine inverse-forcing summability and weighted subtraction
first recover the original graph at that full strip. Only then does a
fixed extra analytic gap give true order2 membership and its O(eta²)
bound. The target may exceed the stored coefficient model.
-/
import EulerLean.Patch.MaterialInitialStripBootstrap

noncomputable section
namespace EulerLean.Patch.MaterialInitialStripGraphBounds
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier MaterialCorrectedDynamics
open scoped Topology
local notation "E"=>Space ℤ

section Source
variable {ρ η ε T:ℝ} (hρ:0<ρ) (hρmax:ρ≤1/4) (hT:0<T) (hη:0<η) (hε:ε^2=1)
variable {g:ℝ→E} {c:ℝ→Plane} {μ:ℝ→Plane→ℝ}
variable (hg:ContinuousOn g (Icc 0 T)) (hgD:ContDiffOn ℝ 1 g (Ioo 0 T)) (hc:ContinuousOn c (Icc 0 T))
variable (hsmall:∀s∈Icc (0:ℝ) T,‖g s‖≤1/1024)
variable (hReal:∀s∈Icc (0:ℝ) T,WienerReality.reality (g s)=g s)
variable (hHigh:∀s∈Icc (0:ℝ) T,WienerProjections.low (g s)=0)
variable (hg2:∀s∈Icc (0:ℝ) T,Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (g s) m‖))
variable {Pe:ℝ×Plane→ℝ} (hPe:ContDiff ℝ (⊤:ℕ∞) Pe) (hcPe:HasCompactSupport Pe)
variable {V:ℝ→Plane→Plane}
variable (he:∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (2*η),
  StreamTestDerivatives.streamTest Pe (η^2*s,x)=V (η^2*s) x)
variable (hCD:∀s∈Ioo (0:ℝ) T,HasDerivAt c (η • RadialExteriorOperator.mean η (V (η^2*s)) (c s)
  (WienerAreaChartGeometry.radialCoefficients hρ.le (g s))) s)
variable (hMoment:∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ τ x • x) volume ∧
  MaterialDiskForcingTime.firstMoment μ τ=c (τ/η^2))
variable {U:Set (ℝ×Plane)} (hU:IsOpen U) (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
variable (hDiv:∀p∈U,PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
variable (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
variable {R A M:ℝ} (hA0:0≤A) (hR:0<R) (hηR:η≤R/4) (hM:0≤M)
variable (hTube:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.closedBall (0:Plane) R,
  (τ,MaterialDiskForcingTime.firstMoment μ τ+z)∈U)
variable (hA:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖fderiv ℝ (V τ) (MaterialDiskForcingTime.firstMoment μ τ+z)‖≤A)
variable (hMat:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖MaterialStreamHessian.materialJacobian (Function.uncurry V) (deriv (MaterialDiskForcingTime.firstMoment μ) τ)
    (τ,MaterialDiskForcingTime.firstMoment μ τ+z)‖≤M)
variable (hODE:∀s∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun t=>coefficients (weight ρ 1) (g t) m)
  (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (g s)) m+
    ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (g s) m+
    WienerSourceNormalRate.forcing hρ.le η (V (η^2*s)) (c s) (g s) m else 0) s)
include hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2 hPe hcPe he hCD hMoment
include hA0 hU hV hDiv hCurl hR hηR hM hTube hA hMat hODE

theorem source_graph_bounds {κ vloc B J K Λ δ:ℝ} (hδ:0<δ) (hκ:κ≤1/4) (hvloc:0≤vloc)
    (hSpeed:vloc<Λ*η^2) (hJ:0≤J)
    (hRawSum:∀s∈Icc (0:ℝ) T,Summable (fun m=>weight (κ-vloc*s) 1 m*
      ‖coefficients (weight ρ 1) (g s) m‖))
    (hRawCap:∀s∈Icc (0:ℝ) T,wienerNorm (κ-vloc*s) 1
      (coefficients (weight ρ 1) (g s))≤1/1024)
    (hGrowth:∀s∈Icc (0:ℝ) T,wienerNorm (κ-vloc*s) 1 (coefficients (weight ρ 1) (g s))≤
      wienerNorm κ 1 (coefficients (weight ρ 1) (g 0))+B*s)
    (hInitial:wienerNorm κ 1 (coefficients (weight ρ 1) (g 0))≤J*η^2)
    (hK:J+16*DiskForcingCoefficients.boundConstant*A<K)
    (hΛ:3*WienerMaterialResidualTame.boundConstant A M*(K+1)≤Λ)
    (hrange:∀s∈Icc (0:ℝ) T,0≤κ-(Λ*η^2)*s ∧ρ≤κ-vloc*s)
    (hHorizon:WienerMaterialResidualTame.boundConstant A M*(K+1)*(η^2*T)<
      K-(J+16*DiskForcingCoefficients.boundConstant*A)):
    ∀s∈Icc (0:ℝ) T,
      Summable (fun m=>weight (κ-(Λ*η^2)*s) 1 m*‖coefficients (weight ρ 1) (g s) m‖) ∧
      wienerNorm (κ-(Λ*η^2)*s) 1 (coefficients (weight ρ 1) (g s))<
        (K+16*DiskForcingCoefficients.boundConstant*A)*η^2 ∧
      Summable (fun m=>weight (κ-(Λ*η^2)*s-δ) 2 m*‖coefficients (weight ρ 1) (g s) m‖) ∧
      wienerNorm (κ-(Λ*η^2)*s-δ) 2 (coefficients (weight ρ 1) (g s))≤
        (1+δ⁻¹)*(K+16*DiskForcingCoefficients.boundConstant*A)*η^2:=by
  have hBoot:=MaterialInitialStripBootstrap.source_bootstrap hρ hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
    hPe hcPe he hCD hMoment hU hV hDiv hCurl hA0 hR hηR hM hTube hA hMat hODE
    hκ hvloc hSpeed hJ hRawSum hRawCap hGrowth hInitial hK hΛ hrange hHorizon
  intro s hs
  let β:ℝ:=κ-(Λ*η^2)*s
  have hw:0≤Λ*η^2:=hvloc.trans hSpeed.le
  have hβq:β≤1/4:=by dsimp only [β];nlinarith only [hκ,mul_nonneg hw hs.1]
  have hf:=MaterialClosedDiskForcing.forcing_bound hT hη hc hMoment hPe he hU hV hDiv hCurl hR hηR hTube hA hβq s hs
  have hi:=inverse_gain hε (MaterialDiskForcingTime.forcing η V μ s) hf.1
  have hInv:wienerNorm β 1 (inverse ε (MaterialDiskForcingTime.forcing η V μ s))≤
      4*wienerNorm β 1 (MaterialDiskForcingTime.forcing η V μ s):=by
    linarith only [hi.2.2,RegularLogRemainderDifference.wienerNorm_nonneg β 2 (inverse ε (MaterialDiskForcingTime.forcing η V μ s))]
  have hSub:=RadialExteriorMonomialBounds.sub_bound (hBoot.1 s hs) hi.1
  have hE:state ρ η ε g V μ s-inverse ε (MaterialDiskForcingTime.forcing η V μ s)=
      coefficients (weight ρ 1) (g s):=by
    change coefficients (weight ρ 1) (g s)+inverse ε (MaterialDiskForcingTime.forcing η V μ s)-
      inverse ε (MaterialDiskForcingTime.forcing η V μ s)=_
    exact add_sub_cancel_right _ _
  rw [hE] at hSub
  have hFirst:wienerNorm β 1 (coefficients (weight ρ 1) (g s))<
      (K+16*DiskForcingCoefficients.boundConstant*A)*η^2:=by
    have hF:=mul_le_mul_of_nonneg_left hf.2 (by norm_num : (0:ℝ)≤4)
    nlinarith only [hSub.2,hInv,hF,hBoot.2.2 s hs]
  have hGain:=WienerDerivativeGain.weighted_bound (by dsimp only [β];linarith only [hδ] : β-δ<β) 1 hSub.1
  have hConst:WienerDerivativeGain.gainConstant (β-δ) β=1+δ⁻¹:=by
    unfold WienerDerivativeGain.gainConstant
    rw [sub_sub_cancel]
  rw [hConst] at hGain
  refine ⟨hSub.1,hFirst,hGain.1,?_⟩
  have hh:=mul_le_mul_of_nonneg_left hFirst.le (by positivity : (0:ℝ)≤1+δ⁻¹)
  exact hGain.2.trans (hh.trans_eq (by ring))

end Source
end EulerLean.Patch.MaterialInitialStripGraphBounds
