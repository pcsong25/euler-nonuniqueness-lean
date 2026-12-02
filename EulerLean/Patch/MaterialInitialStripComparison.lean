/-
Actual two-path material comparison from initial-strip bootstraps,
source PDF87--88. Each SAME source path first supplies genuine original
graph sums and absolute caps through the proved corrected-state bootstrap.
The moving-strip comparison then uses a fixed extra analytic gap and
literal original translated exterior gradients. Their continuity and time
integrability are derived from the actual smooth fields and closed tubes.
No O(eta²) deformation cap, difference energy, Delta integrability, Delta time
derivative or comparison bound is supplied. The actual local trajectories,
coefficient equations and retained local-construction growth remain honest
prior inputs; this is not an existence or uniform continuation theorem.
-/
import EulerLean.Patch.MaterialInitialStripGraphBounds
import EulerLean.Patch.WienerMovingLocalSourceComparison

noncomputable section
namespace EulerLean.Patch.MaterialInitialStripComparison
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier
open scoped Topology
local notation "E"=>Space ℤ

theorem source_comparison {ρ η ε T R A M κ J K Λ δ:ℝ}
    (hρ:0<ρ) (hρmax:ρ≤1/4) (hη:0<η) (hη1:η≤1) (hε:ε^2=1) (hT:0<T)
    (hR:0<R) (hηR:η≤R/4) (hA0:0≤A) (hM0:0≤M) (hJ:0≤J) (hδ:0<δ) (hκ:κ≤1/4)
    {g:Fin 2→ℝ→E} {c:Fin 2→ℝ→Plane} {μ:Fin 2→ℝ→Plane→ℝ}
    {V:Fin 2→ℝ→Plane→Plane} {Pe:Fin 2→ℝ×Plane→ℝ} {U:Fin 2→Set (ℝ×Plane)}
    (hg:∀i,ContinuousOn (g i) (Icc 0 T)) (hgD:∀i,ContDiffOn ℝ 1 (g i) (Ioo 0 T))
    (hc:∀i,ContinuousOn (c i) (Icc 0 T))
    (hsmall:∀i,∀s∈Icc (0:ℝ) T,‖g i s‖≤1/1024)
    (hReal:∀i,∀s∈Icc (0:ℝ) T,WienerReality.reality (g i s)=g i s)
    (hHigh:∀i,∀s∈Icc (0:ℝ) T,WienerProjections.low (g i s)=0)
    (hg2:∀i,∀s∈Icc (0:ℝ) T,Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (g i s) m‖))
    (hPe:∀i,ContDiff ℝ (⊤:ℕ∞) (Pe i)) (hcPe:∀i,HasCompactSupport (Pe i))
    (he:∀i,∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c i s) (2*η),
      StreamTestDerivatives.streamTest (Pe i) (η^2*s,x)=V i (η^2*s) x)
    (hCD:∀i,∀s∈Ioo (0:ℝ) T,HasDerivAt (c i)
      (η • RadialExteriorOperator.mean η (V i (η^2*s)) (c i s)
        (WienerAreaChartGeometry.radialCoefficients hρ.le (g i s))) s)
    (hMoment:∀i,∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ i τ x • x) volume ∧
      MaterialDiskForcingTime.firstMoment (μ i) τ=c i (τ/η^2))
    (hU:∀i,IsOpen (U i)) (hV:∀i,ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry (V i)) (U i))
    (hDiv:∀i,∀p∈U i,PlanarDivCurl.divergenceMap (fderiv ℝ (V i p.1) p.2)=0)
    (hCurl:∀i,∀p∈U i,PlanarConvection.curlMap (fderiv ℝ (V i p.1) p.2)=0)
    (hTube:∀i,∀τ∈Icc (0:ℝ) (η^2*T),∀z∈Metric.closedBall (0:Plane) R,
      (τ,MaterialDiskForcingTime.firstMoment (μ i) τ+z)∈U i)
    (hA:∀i,∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
      ‖fderiv ℝ (V i τ) (MaterialDiskForcingTime.firstMoment (μ i) τ+z)‖≤A)
    (hMat:∀i,∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry (V i))
        (deriv (MaterialDiskForcingTime.firstMoment (μ i)) τ)
        (τ,MaterialDiskForcingTime.firstMoment (μ i) τ+z)‖≤M)
    (hODE:∀i,∀s∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun t=>coefficients (weight ρ 1) (g i t) m)
      (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (g i s)) m+
        ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (g i s) m+
        WienerSourceNormalRate.forcing hρ.le η (V i (η^2*s)) (c i s) (g i s) m else 0) s)
    {vloc B:Fin 2→ℝ} (hvloc:∀i,0≤vloc i) (hSpeed:∀i,vloc i<Λ*η^2)
    (hRawSum:∀i,∀s∈Icc (0:ℝ) T,Summable (fun m=>weight (κ-vloc i*s) 1 m*
      ‖coefficients (weight ρ 1) (g i s) m‖))
    (hRawCap:∀i,∀s∈Icc (0:ℝ) T,wienerNorm (κ-vloc i*s) 1
      (coefficients (weight ρ 1) (g i s))≤1/1024)
    (hGrowth:∀i,∀s∈Icc (0:ℝ) T,wienerNorm (κ-vloc i*s) 1 (coefficients (weight ρ 1) (g i s))≤
      wienerNorm κ 1 (coefficients (weight ρ 1) (g i 0))+B i*s)
    (hInitial:∀i,wienerNorm κ 1 (coefficients (weight ρ 1) (g i 0))≤J*η^2)
    (hK:J+16*DiskForcingCoefficients.boundConstant*A<K)
    (hΛ:3*WienerMaterialResidualTame.boundConstant A M*(K+1)≤Λ)
    (hrange:∀s∈Icc (0:ℝ) T,0≤κ-(Λ*η^2)*s-δ ∧ρ≤κ-(Λ*η^2)*s)
    (hHorizon:WienerMaterialResidualTame.boundConstant A M*(K+1)*(η^2*T)<
      K-(J+16*DiskForcingCoefficients.boundConstant*A))
    (hCap:(K+16*DiskForcingCoefficients.boundConstant*A)*η^2≤1/64)
    (hAbs:WienerDifferenceRadiusBounds.boundConstant A (K+16*DiskForcingCoefficients.boundConstant*A) δ≤(2/3:ℝ)*Λ):
    let Δ:=TranslatedGradientDifference.norm R (fun s=>V 0 (η^2*s)) (fun s=>V 1 (η^2*s)) (c 0) (c 1)
    let D:=fun s=>wienerNorm (κ-(Λ*η^2)*s-δ) 1 (coefficients (weight ρ 1) (g 0 s-g 1 s))
    let C:=WienerDifferenceRadiusBounds.boundConstant A (K+16*DiskForcingCoefficients.boundConstant*A) δ
    ContinuousOn Δ (Icc 0 T) ∧ IntervalIntegrable Δ volume 0 T ∧ ContinuousOn D (Icc 0 T) ∧
      (∀a∈Icc (0:ℝ) T,∀b∈Icc a T,D b≤D a+C*η^2*(∫s in a..b,D s+Δ s)) ∧
      (∀s∈Icc (0:ℝ) T,D s≤(D 0+C*η^2*(∫t in 0..s,Δ t))*Real.exp (C*η^2*s)) ∧
      (g 0 0=g 1 0→∀s∈Icc (0:ℝ) T,D s≤C*η^2*(∫t in 0..s,Δ t)*Real.exp (C*η^2*s)):=by
  have hCd:=DiskForcingCoefficients.boundConstant_pos.le
  have hK0:0≤J+16*DiskForcingCoefficients.boundConstant*A:=by positivity
  have hKn:0≤K:=hK0.trans hK.le
  have hJg:0≤K+16*DiskForcingCoefficients.boundConstant*A:=by positivity
  have hw:0≤Λ*η^2:=(hvloc 0).trans (hSpeed 0).le
  have hCenter (i:Fin 2) (s:ℝ) (hs:s∈Icc (0:ℝ) T):
      MaterialDiskForcingTime.firstMoment (μ i) (η^2*s)=c i s:=by
    have ht:η^2*s∈Icc (0:ℝ) (η^2*T):=
      ⟨mul_nonneg (sq_nonneg η) hs.1,mul_le_mul_of_nonneg_left hs.2 (sq_nonneg η)⟩
    simpa only [mul_div_cancel_left₀ s (pow_ne_zero 2 hη.ne')] using (hMoment i (η^2*s) ht).2
  have hGraph (i:Fin 2):=MaterialInitialStripGraphBounds.source_graph_bounds hρ hρmax hT hη hε
    (hg i) (hgD i) (hc i) (hsmall i) (hReal i) (hHigh i) (hg2 i) (hPe i) (hcPe i) (he i)
    (hCD i) (hMoment i) (hU i) (hV i) (hDiv i) (hCurl i) hA0 hR hηR hM0
    (fun τ ht=>hTube i τ (Ioo_subset_Icc_self ht)) (hA i) (hMat i) (hODE i)
    hδ hκ (hvloc i) (hSpeed i) hJ (hRawSum i) (hRawCap i) (hGrowth i) (hInitial i) hK hΛ
    (fun s hs=>⟨by linarith only [(hrange s hs).1,hδ],by
      have hTime:=mul_le_mul_of_nonneg_right (hSpeed i).le hs.1
      linarith only [(hrange s hs).2,hTime]⟩) hHorizon
  have hTC (i:Fin 2) (s:ℝ) (hs:s∈Icc (0:ℝ) T) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) R):
      (η^2*s,c i s+z)∈U i:=by
    rw [←hCenter i s hs]
    exact hTube i (η^2*s)
      ⟨mul_nonneg (sq_nonneg η) hs.1,mul_le_mul_of_nonneg_left hs.2 (sq_nonneg η)⟩ z hz
  have hAB (i:Fin 2) (s:ℝ) (hs:s∈Ioo (0:ℝ) T) (x:Plane) (hx:x∈Metric.sphere (c i s) R):
      ‖fderiv ℝ (V i (η^2*s)) x‖≤A:=by
    have hz:x-c i s∈Metric.sphere (0:Plane) R:=by
      simpa only [Metric.mem_sphere,dist_eq_norm,dist_zero_right,sub_zero] using hx
    have ht:η^2*s∈Ioo (0:ℝ) (η^2*T):=
      ⟨mul_pos (sq_pos_of_pos hη) hs.1,mul_lt_mul_of_pos_left hs.2 (sq_pos_of_pos hη)⟩
    simpa only [hCenter i s (Ioo_subset_Icc_self hs),add_sub_cancel] using hA i (η^2*s) ht (x-c i s) hz
  have hResult:=WienerMovingLocalSourceComparison.source_comparison hρ.le hρmax hη hη1 hε hT.le
    hR hηR hA0 hJg hδ hw (hgD 0) (hgD 1) (hg 0) (hg 1) (hc 0) (hc 1)
    (fun s hs=>(hsmall 0 s hs).trans (by norm_num)) (fun s hs=>(hsmall 1 s hs).trans (by norm_num))
    (fun s hs=>hHigh 0 s (Ioo_subset_Icc_self hs)) (fun s hs=>hHigh 1 s (Ioo_subset_Icc_self hs))
    (fun s hs=>hReal 0 s (Ioo_subset_Icc_self hs)) (fun s hs=>hReal 1 s (Ioo_subset_Icc_self hs))
    (fun s hs=>hg2 0 s (Ioo_subset_Icc_self hs)) (fun s hs=>hg2 1 s (Ioo_subset_Icc_self hs))
    (hU 0) (hU 1) (hV 0) (hV 1) (hDiv 0) (hCurl 0) (hDiv 1) (hCurl 1)
    (hTC 0) (hTC 1) (hAB 0) (hAB 1) (hODE 0) (hODE 1)
    (fun s hs=>⟨(hrange s hs).1,(hrange s hs).2,by
      nlinarith only [hκ,mul_nonneg hw hs.1]⟩)
    (fun s hs=>(hGraph 0 s hs).1) (fun s hs=>(hGraph 1 s hs).1)
    (fun s hs=>(hGraph 0 s hs).2.1.le) (fun s hs=>(hGraph 1 s hs).2.1.le) hCap
    (by nlinarith only [mul_le_mul_of_nonneg_right hAbs (sq_nonneg η)])
  refine ⟨hResult.1,hResult.2.1,hResult.2.2.1,hResult.2.2.2.1,hResult.2.2.2.2,?_⟩
  intro hStart s hs
  simpa only [hStart,sub_self,coefficients,wienerNorm,lp.coeFn_zero,Pi.zero_apply,norm_zero,mul_zero,tsum_zero,zero_add]
    using hResult.2.2.2.2 s hs

end EulerLean.Patch.MaterialInitialStripComparison
