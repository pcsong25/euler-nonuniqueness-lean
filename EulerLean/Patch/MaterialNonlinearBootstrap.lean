/-
Actual original-material full-norm nonlinear bootstrap, source PDF87.
The closed energy, full time integrability, norm continuity and tame
residual are all derived from the SAME original source path. Sharp closed
disk forcing and the actual small INITIAL graph derive Q(0)=O(eta^2).
A genuine first contact is then contradicted using a physical-time
horizon and a strip speed Lambda*eta^2. No stopped future norm, energy,
forcing derivative, norm continuity, crossing or lifetime oracle is input.
The supplied contour/centroid/ODE/moment are the already proved material
factory intermediates; extending that actual local path remains separate.
-/
import EulerLean.Patch.MaterialClosedEnergy
import EulerLean.Patch.MaterialMovingResidualTame
import EulerLean.Patch.MaterialClosedDiskForcing
import EulerLean.Foundation.IntegratedNonlinearAbsorption

noncomputable section
namespace EulerLean.Patch.MaterialNonlinearBootstrap
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier MaterialCorrectedDynamics
open WienerRadiusRestriction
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

theorem source_bootstrap {ρ₀ βmax J K Λ:ℝ} (hJ:0≤J) (hInitial:‖g 0‖≤J*η^2)
    (hK:J+16*DiskForcingCoefficients.boundConstant*A<K)
    (hΛ:3*WienerMaterialResidualTame.boundConstant A M*(K+1)≤Λ) (hgap:βmax<ρ)
    (hrange:∀t∈Icc (0:ℝ) T,0<ρ₀-(Λ*η^2)*t ∧ ρ₀-(Λ*η^2)*t≤βmax)
    (hHorizon:WienerMaterialResidualTame.boundConstant A M*(K+1)*(η^2*T)<
      K-(J+16*DiskForcingCoefficients.boundConstant*A)):
    (∀t∈Icc (0:ℝ) T,wienerNorm (ρ₀-(Λ*η^2)*t) 1 (state ρ η ε g V μ t)<K*η^2) ∧
    ∀a∈Icc (0:ℝ) T,∀b∈Icc a T,
      wienerNorm (ρ₀-(Λ*η^2)*b) 1 (state ρ η ε g V μ b)+
        (Λ/3)*η^2*(∫t in a..b,wienerNorm (ρ₀-(Λ*η^2)*t) 2 (state ρ η ε g V μ t))≤
      wienerNorm (ρ₀-(Λ*η^2)*a) 1 (state ρ η ε g V μ a)+
        WienerMaterialResidualTame.boundConstant A M*(K+1)*η^4*(b-a) ∧
      wienerNorm (ρ₀-(Λ*η^2)*b) 1 (state ρ η ε g V μ b)≤
      wienerNorm (ρ₀-(Λ*η^2)*a) 1 (state ρ η ε g V μ a)+
        WienerMaterialResidualTame.boundConstant A M*(K+1)*η^4*(b-a):=by
  have hCd:=DiskForcingCoefficients.boundConstant_pos.le
  have hC0:0≤WienerMaterialResidualTame.boundConstant A M:=
    zero_le_one.trans (WienerMaterialResidualTame.one_le_boundConstant hA0 hM)
  have hK0:0≤J+16*DiskForcingCoefficients.boundConstant*A:=by positivity
  have hKnonneg:0≤K:=hK0.trans hK.le
  have hΛ0:0≤Λ:=(by positivity : 0≤3*WienerMaterialResidualTame.boundConstant A M*(K+1)).trans hΛ
  have hE:=MaterialClosedEnergy.source_energy hρ hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
    hPe hcPe he hCD hMoment hU hV hDiv hCurl hA0 hR hηR hM hTube hA hMat hODE
    (mul_nonneg hΛ0 (sq_nonneg η)) hgap (fun t ht=>⟨(hrange t ht).1.le,(hrange t ht).2⟩)
  have h0:0∈Icc (0:ℝ) T:=⟨le_rfl,hT.le⟩
  have hρ₀:ρ₀≤ρ:=by simpa only [mul_zero,sub_zero] using (hrange 0 h0).2.trans hgap.le
  have hρ₀q:ρ₀≤1/4:=hρ₀.trans hρmax
  let G:ℝ→E:=fun t=>radiusOperator hρ₀ 1 (g t)
  have hState:state ρ₀ η ε G V μ 0=state ρ η ε g V μ 0:=
    WienerCorrectedRadiusCompatibility.material_state hρ₀ η ε g V μ 0
  have hInitBound:=MaterialClosedDiskForcing.state_bound hT hη hc hMoment hPe he hU hV hDiv hCurl
    hR hηR hTube hA hρ₀q hε G 0 h0
  have hQ0:wienerNorm (ρ₀-(Λ*η^2)*0) 1 (state ρ η ε g V μ 0)≤
      (J+16*DiskForcingCoefficients.boundConstant*A)*η^2:=by
    simp only [mul_zero,sub_zero]
    rw [hState] at hInitBound
    have hGn:‖G 0‖≤‖g 0‖:=WienerChartRadiusCompatibility.norm_radius_le hρ₀ (g 0)
    nlinarith only [hInitBound.2,hGn,hInitial]
  have hInterior:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),t∈Ioo (0:ℝ) T:=by
    rw [←Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ:=(volume:Measure ℝ)) (a:=0) (b:=T))]
    exact ae_restrict_mem measurableSet_Ioo
  have hRate:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),
      wienerNorm (ρ₀-(Λ*η^2)*t) 1 (remainder hρ.le η ε g c V μ t)≤
      WienerMaterialResidualTame.boundConstant A M*
        ((wienerNorm (ρ₀-(Λ*η^2)*t) 1 (state ρ η ε g V μ t)+η^2)*
          wienerNorm (ρ₀-(Λ*η^2)*t) 2 (state ρ η ε g V μ t)+
          η^2*(wienerNorm (ρ₀-(Λ*η^2)*t) 1 (state ρ η ε g V μ t)+η^2)):=by
    filter_upwards [hInterior] with t ht
    exact (MaterialMovingResidualTame.source_bound hρ hρmax hT.le hη hε hg hc hsmall hReal hHigh
      hPe hcPe he hCD hMoment hU hV hDiv hCurl hA0 hM hR hηR hTube hA hMat
      (hrange t (Ioo_subset_Icc_self ht)).1
      ((hrange t (Ioo_subset_Icc_self ht)).2.trans_lt hgap) ht).2
  exact IntegratedNonlinearAbsorption.bootstrap hT.le hη hC0 hK0 hK hΛ
    hE.1 hE.2.1 hE.2.2.1
    (Eventually.of_forall (fun t=>tsum_nonneg (fun m=>mul_nonneg (weight_pos _ _ m).le (norm_nonneg _))))
    hRate hE.2.2.2 hQ0 hHorizon

end Source
end EulerLean.Patch.MaterialNonlinearBootstrap
