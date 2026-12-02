/-
Actual original graph deformation bounds from the proved material
nonlinear bootstrap, source PDF87. The same actual corrected state and
closed sharp disk forcing bound the ORIGINAL graph in the moving order1
norm. A true fixed positive analytic gap then derives order2 summability
and the order2 small cap below that strip. Neither graph cap nor higher
norm smallness is assumed. This is an a priori estimate on the supplied
actual material path, not a uniform existence or continuation claim.
-/
import EulerLean.Patch.MaterialNonlinearBootstrap

noncomputable section
namespace EulerLean.Patch.MaterialDeformationBounds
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
theorem source_graph_bounds {ρ₀ βmax J K Λ δ:ℝ} (hδ:0<δ) (hJ:0≤J) (hInitial:‖g 0‖≤J*η^2)
    (hK:J+16*DiskForcingCoefficients.boundConstant*A<K)
    (hΛ:3*WienerMaterialResidualTame.boundConstant A M*(K+1)≤Λ) (hgap:βmax<ρ)
    (hrange:∀t∈Icc (0:ℝ) T,0<ρ₀-(Λ*η^2)*t ∧ ρ₀-(Λ*η^2)*t≤βmax)
    (hHorizon:WienerMaterialResidualTame.boundConstant A M*(K+1)*(η^2*T)<
      K-(J+16*DiskForcingCoefficients.boundConstant*A)) :
    ∀t∈Icc (0:ℝ) T,
      Summable (fun m=>weight (ρ₀-(Λ*η^2)*t) 1 m*‖coefficients (weight ρ 1) (g t) m‖) ∧
      wienerNorm (ρ₀-(Λ*η^2)*t) 1 (coefficients (weight ρ 1) (g t))<
        (K+16*DiskForcingCoefficients.boundConstant*A)*η^2 ∧
      Summable (fun m=>weight (ρ₀-(Λ*η^2)*t-δ) 2 m*‖coefficients (weight ρ 1) (g t) m‖) ∧
      wienerNorm (ρ₀-(Λ*η^2)*t-δ) 2 (coefficients (weight ρ 1) (g t))≤
        (1+δ⁻¹)*(K+16*DiskForcingCoefficients.boundConstant*A)*η^2:=by
  have hBoot:=MaterialNonlinearBootstrap.source_bootstrap hρ hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
    hPe hcPe he hCD hMoment hU hV hDiv hCurl hA0 hR hηR hM hTube hA hMat hODE
    hJ hInitial hK hΛ hgap hrange hHorizon
  intro t ht
  let β:ℝ:=ρ₀-(Λ*η^2)*t
  have hbr:β<ρ:=(hrange t ht).2.trans_lt hgap
  have hF:=MaterialClosedDiskForcing.forcing_bound hT hη hc hMoment hPe he hU hV hDiv hCurl hR hηR hTube hA
    (hbr.le.trans hρmax) t ht
  have hG2:=WienerDerivativeGain.output_weighted_summability hbr 1 (g t)
  have hCirc:=CircularForcingCorrection.weighted_bounds hε (coefficients (weight ρ 1) (g t))
    (MaterialDiskForcingTime.forcing η V μ t) hG2.1 hF.1
  have hG1:=WienerNormalRemainder.summable_lower (k:=1) hG2.1
  have hFirst:wienerNorm β 1 (coefficients (weight ρ 1) (g t))<
      (K+16*DiskForcingCoefficients.boundConstant*A)*η^2:=by
    have hc:wienerNorm β 1 (coefficients (weight ρ 1) (g t))≤
        wienerNorm β 1 (state ρ η ε g V μ t)+4*wienerNorm β 1 (MaterialDiskForcingTime.forcing η V μ t):=
      hCirc.2.2.2.1
    have hf:=mul_le_mul_of_nonneg_left hF.2 (by norm_num : (0:ℝ)≤4)
    nlinarith only [hc,hf,hBoot.1 t ht]
  have hsm:β-δ<β:=by linarith only [hδ]
  have hGain:=WienerDerivativeGain.weighted_bound hsm 1 hG1.1
  have hConst:WienerDerivativeGain.gainConstant (β-δ) β=1+δ⁻¹:=by
    unfold WienerDerivativeGain.gainConstant
    rw [sub_sub_cancel]
  rw [hConst] at hGain
  refine ⟨hG1.1,hFirst,hGain.1,?_⟩
  have hh:=mul_le_mul_of_nonneg_left hFirst.le (by positivity : (0:ℝ)≤1+δ⁻¹)
  exact hGain.2.trans (hh.trans_eq (by ring))

end Source
end EulerLean.Patch.MaterialDeformationBounds
