/-
Actual normalized exterior observer comparison, source PDF88/(3.19).
Both ORIGINAL AE tag-weighted integrals are proved integrable and
identified by actual physical affine Jacobians before subtraction.
The SAME two actual material paths supply the absolute graph bounds and
original graph comparison. Literal translated exterior gradients supply
Delta, including its finite norm/point bounds; no Delta derivative occurs.

The original spatial gradient bound is on the closed physical time slab,
as in the supremum in source3.15. The material bound remains interior;
no endpoint center jet is assumed. The result retains the small graph
factor in field differences and uses no O(eta²) cap or comparison oracle.
The actual constructed paths/ODEs remain prior inputs; uniform source
continuation and the final named Lemma3.4 are separate.
-/
import EulerLean.Patch.MaterialInitialStripComparison
import EulerLean.Patch.WeightedRadialObserverDifference
import EulerLean.Patch.MaterialObserverIntegral

noncomputable section
namespace EulerLean.Patch.MaterialObserverComparison
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier
open scoped Topology
local notation "E"=>Space ℤ

theorem source_bounds {ρ η ε T R A M κ J K Λ δ:ℝ}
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
    (hA:∀i,∀τ∈Icc (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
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
    (hAbs:WienerDifferenceRadiusBounds.boundConstant A (K+16*DiskForcingCoefficients.boundConstant*A) δ≤(2/3:ℝ)*Λ)
    {s:ℝ} (hs:s∈Icc (0:ℝ) T)
    (hTag:∀i,μ i (η^2*s)=ᵐ[volume] TranslatedRadialDensityPath.density η (c i s)
      (WienerRadialChart.radius hρ.le (WienerAreaChart.coordinate hρ.le (g i s))))
    (hStart:g 0 0=g 1 0):
    let Δ:=TranslatedGradientDifference.norm R (fun t=>V 0 (η^2*t)) (fun t=>V 1 (η^2*t)) (c 0) (c 1)
    let D:=wienerNorm (κ-(Λ*η^2)*s-δ) 1 (coefficients (weight ρ 1) (g 0 s-g 1 s))
    let Jg:=K+16*DiskForcingCoefficients.boundConstant*A
    let C:=WienerDifferenceRadiusBounds.boundConstant A Jg δ
    let O:=fun i:Fin 2=>(∫x:Plane,μ i (η^2*s) x • V i (η^2*s) x)-V i (η^2*s) (c i s)
    (∀i,Integrable (fun x:Plane=>μ i (η^2*s) x • V i (η^2*s) x) volume) ∧
      ‖O 0-O 1‖≤96*η^2/R*(A*D+Jg*η^2*Δ s) ∧
      ‖O 0-O 1‖≤96*η^2/R*(A*(C*η^2*(∫t in 0..s,Δ t)*Real.exp (C*η^2*s))+Jg*η^2*Δ s):=by
  have hAi:∀i,∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
      ‖fderiv ℝ (V i τ) (MaterialDiskForcingTime.firstMoment (μ i) τ+z)‖≤A:=
    fun i τ ht=>hA i τ (Ioo_subset_Icc_self ht)
  have hCompare:=MaterialInitialStripComparison.source_comparison hρ hρmax hη hη1 hε hT
    hR hηR hA0 hM0 hJ hδ hκ hg hgD hc hsmall hReal hHigh hg2 hPe hcPe he hCD hMoment
    hU hV hDiv hCurl hTube hAi hMat hODE hvloc hSpeed hRawSum hRawCap hGrowth hInitial hK hΛ
    hrange hHorizon hCap hAbs
  have hCenter (i:Fin 2) (s:ℝ) (hs:s∈Icc (0:ℝ) T):
      MaterialDiskForcingTime.firstMoment (μ i) (η^2*s)=c i s:=by
    have ht:η^2*s∈Icc (0:ℝ) (η^2*T):=
      ⟨mul_nonneg (sq_nonneg η) hs.1,mul_le_mul_of_nonneg_left hs.2 (sq_nonneg η)⟩
    simpa only [mul_div_cancel_left₀ s (pow_ne_zero 2 hη.ne')] using (hMoment i (η^2*s) ht).2
  have hGraph (i:Fin 2):=MaterialInitialStripGraphBounds.source_graph_bounds hρ hρmax hT hη hε
    (hg i) (hgD i) (hc i) (hsmall i) (hReal i) (hHigh i) (hg2 i) (hPe i) (hcPe i) (he i)
    (hCD i) (hMoment i) (hU i) (hV i) (hDiv i) (hCurl i) hA0 hR hηR hM0
    (fun τ ht=>hTube i τ (Ioo_subset_Icc_self ht)) (hAi i) (hMat i) (hODE i)
    hδ hκ (hvloc i) (hSpeed i) hJ (hRawSum i) (hRawCap i) (hGrowth i) (hInitial i) hK hΛ
    (fun s hs=>⟨by linarith only [(hrange s hs).1,hδ],by
      have hTime:=mul_le_mul_of_nonneg_right (hSpeed i).le hs.1
      linarith only [(hrange s hs).2,hTime]⟩) hHorizon
  have hTC (i:Fin 2) (s:ℝ) (hs:s∈Icc (0:ℝ) T) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) R):
      (η^2*s,c i s+z)∈U i:=by
    rw [←hCenter i s hs]
    exact hTube i (η^2*s)
      ⟨mul_nonneg (sq_nonneg η) hs.1,mul_le_mul_of_nonneg_left hs.2 (sq_nonneg η)⟩ z hz
  let S:Fin 2→Set Plane:=fun i=>(fun x:Plane=>(η^2*s,x)) ⁻¹' U i
  have hS (i:Fin 2):IsOpen (S i):=(hU i).preimage (continuous_const.prodMk continuous_id)
  have hVs (i:Fin 2):DifferentiableOn ℝ (V i (η^2*s)) (S i):=
    ((hV i).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx=>hx)).differentiableOn (by simp)
  have hBalls (i:Fin 2):Metric.closedBall (c i s) R⊆S i:=by
    intro x hx
    have hz:x-c i s∈Metric.closedBall (0:Plane) R:=by
      simpa only [Metric.mem_closedBall,dist_eq_norm,dist_zero_right,sub_zero] using hx
    change (η^2*s,x)∈U i
    simpa only [add_sub_cancel] using hTC i s hs (x-c i s) hz
  have hBound (x:Plane) (hx:x∈Metric.sphere (c 0 s) R):‖fderiv ℝ (V 0 (η^2*s)) x‖≤A:=by
    have hz:x-c 0 s∈Metric.sphere (0:Plane) R:=by
      simpa only [Metric.mem_sphere,dist_eq_norm,dist_zero_right,sub_zero] using hx
    have ht:η^2*s∈Icc (0:ℝ) (η^2*T):=
      ⟨mul_nonneg (sq_nonneg η) hs.1,mul_le_mul_of_nonneg_left hs.2 (sq_nonneg η)⟩
    simpa only [hCenter 0 s hs,add_sub_cancel] using hA 0 (η^2*s) ht (x-c 0 s) hz
  let V₀:Fin 2→ℝ→Plane→Plane:=fun i t=>V i (η^2*t)
  let U₀:Fin 2→Set (ℝ×Plane):=fun i=>(fun p:ℝ×Plane=>(η^2*p.1,p.2)) ⁻¹' U i
  have hMap:ContDiff ℝ (⊤:ℕ∞) (fun p:ℝ×Plane=>(η^2*p.1,p.2)):=
    (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
  have hU₀ (i:Fin 2):IsOpen (U₀ i):=(hU i).preimage hMap.continuous
  have hV₀ (i:Fin 2):ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry (V₀ i)) (U₀ i):=
    (hV i).comp hMap.contDiffOn (fun p hp=>hp)
  have hDelta:=TranslatedGradientDifference.properties hT.le hR (hc 0) (hc 1)
    (hU₀ 0) (hU₀ 1) (hV₀ 0) (hV₀ 1) (hTC 0) (hTC 1)
  let Δ:=TranslatedGradientDifference.norm R (V₀ 0) (V₀ 1) (c 0) (c 1)
  have hΔ0:0≤Δ s:=ENNReal.toReal_nonneg
  have hSum (i:Fin 2):Summable (fun m=>weight (κ-(Λ*η^2)*s-δ) 1 m*
      ‖coefficients (weight ρ 1) (g i s) m‖):=
    (WienerNormalRemainder.summable_lower (k:=1) (hGraph i s hs).2.2.1).1
  have hDiff:Summable (fun m=>weight (κ-(Λ*η^2)*s-δ) 1 m*
      ‖coefficients (weight ρ 1) (g 0 s-g 1 s) m‖):=by
    rw [WienerLogDifference.coefficients_sub]
    exact (RadialExteriorMonomialBounds.sub_bound (hSum 0) (hSum 1)).1
  have hStatic:=WeightedRadialObserverDifference.weighted_difference hρ.le (hrange s hs).1 (hrange s hs).2
    (g 0 s) (g 1 s) ((hsmall 0 s hs).trans (by norm_num)) ((hsmall 1 s hs).trans (by norm_num))
    (hHigh 0 s hs) (hHigh 1 s hs) (hReal 0 s hs) (hReal 1 s hs) hDiff (hGraph 1 s hs).1
    (hS 0) (hS 1) (hVs 0) (hVs 1) (fun x hx=>hDiv 0 (η^2*s,x) hx)
    (fun x hx=>hCurl 0 (η^2*s,x) hx) (fun x hx=>hDiv 1 (η^2*s,x) hx)
    (fun x hx=>hCurl 1 (η^2*s,x) hx) hR hA0 hΔ0 (hBalls 0) (hBalls 1) hBound
    (fun z hz=>(hDelta.1 s hs).2 z (Metric.sphere_subset_closedBall hz)) hη hηR
  have hOriginal (i:Fin 2):=MaterialObserverIntegral.error_eq hρ.le hη (g i s)
    ((hsmall i s hs).trans (by norm_num)) (c i s)
    ((StreamTestDerivatives.contDiff_streamTest (hPe i)).continuous.comp (continuous_const.prodMk continuous_id))
    (he i s hs) (hTag i)
  have hFirst:‖((∫x:Plane,μ 0 (η^2*s) x • V 0 (η^2*s) x)-V 0 (η^2*s) (c 0 s))-
      ((∫x:Plane,μ 1 (η^2*s) x • V 1 (η^2*s) x)-V 1 (η^2*s) (c 1 s))‖≤
      96*η^2/R*(A*wienerNorm (κ-(Λ*η^2)*s-δ) 1 (coefficients (weight ρ 1) (g 0 s-g 1 s))+
        (K+16*DiskForcingCoefficients.boundConstant*A)*η^2*Δ s):=by
    rw [(hOriginal 0).2.2,(hOriginal 1).2.2]
    apply hStatic.trans
    have hh:=mul_le_mul_of_nonneg_left (hGraph 1 s hs).2.1.le hΔ0
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0≤96*η^2/R)
    nlinarith only [hh]
  refine ⟨fun i=>(hOriginal i).1,hFirst,?_⟩
  apply hFirst.trans
  have hh:=mul_le_mul_of_nonneg_left (hCompare.2.2.2.2.2 hStart s hs) hA0
  exact mul_le_mul_of_nonneg_left (add_le_add hh le_rfl) (by positivity : 0≤96*η^2/R)

end EulerLean.Patch.MaterialObserverComparison
