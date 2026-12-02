/-
ALL derivative orders of ORIGINAL material self-field differences,
source3.18. Both SAME actual source paths first give genuine available
sums/caps and the original Delta-only graph comparison. Actual target
weighted summability is derived before the physical all-order estimate.
Literal AE radial-tag representations and global canonical recentering
identify the ORIGINAL fields and all of their REAL iterated Frechet
derivatives, with actual circulation and physical radius. The conclusion
retains the literal current graph difference as in3.18 and also its proved
proportional integral bound. No all-order estimate, desired derivative,
graph cap/comparison oracle, uniform lifetime or namedLemma3.4 is input.
-/
import EulerLean.Patch.MaterialInitialStripComparison
import EulerLean.Patch.SameCenteredAllDerivativeComparison

noncomputable section
namespace EulerLean.Patch.MaterialSelfFieldAllOrders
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
    (hAbs:WienerDifferenceRadiusBounds.boundConstant A (K+16*DiskForcingCoefficients.boundConstant*A) δ≤(2/3:ℝ)*Λ)
    {a:ℝ} (ha:0<a) (Γ:ℝ) (b₁ b₂ b x:Plane) (hfar:4*a≤‖x-b‖)
    {ν:Fin 2→Plane→ℝ} {s:ℝ} (hs:s∈Icc (0:ℝ) T)
    (hν₁:ν 0=ᵐ[volume] TranslatedRadialDensityPath.density a b₁
      (WienerRadialChart.radius hρ.le (WienerAreaChart.coordinate hρ.le (g 0 s))))
    (hν₂:ν 1=ᵐ[volume] TranslatedRadialDensityPath.density a b₂
      (WienerRadialChart.radius hρ.le (WienerAreaChart.coordinate hρ.le (g 1 s))))
    (hStart:g 0 0=g 1 0) (n:ℕ):
    let C:=WienerDifferenceRadiusBounds.boundConstant A (K+16*DiskForcingCoefficients.boundConstant*A) δ
    let Δ:=TranslatedGradientDifference.norm R (fun t=>V 0 (η^2*t)) (fun t=>V 1 (η^2*t)) (c 0) (c 1)
    let D:=wienerNorm (κ-(Λ*η^2)*s-δ) 1 (coefficients (weight ρ 1) (g 0 s-g 1 s))
    let F:=C*η^2*(∫t in 0..s,Δ t)*Real.exp (C*η^2*s)
    let u:Plane→Plane:=fun z=>canonicalVelocity (fun y=>Γ*ν 0 y) (z+b₁-b)-
      canonicalVelocity (fun y=>Γ*ν 1 y) (z+b₂-b)
    Integrable (fun y:Plane=>(Γ*ν 0 y) • kernel (x+b₁-b-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*ν 1 y) • kernel (x+b₂-b-y)) volume ∧
    ContDiffAt ℝ (⊤:ℕ∞) u x ∧
      ‖iteratedFDeriv ℝ n u x‖≤SameCenteredAllDerivativeBounds.derivativeConstant n*
        |Γ| *a^2/‖x-b‖^(n+3)*D ∧
      ‖iteratedFDeriv ℝ n u x‖≤SameCenteredAllDerivativeBounds.derivativeConstant n*
        |Γ| *a^2/‖x-b‖^(n+3)*F:=by
  have hCompare:=MaterialInitialStripComparison.source_comparison hρ hρmax hη hη1 hε hT
    hR hηR hA0 hM0 hJ hδ hκ hg hgD hc hsmall hReal hHigh hg2 hPe hcPe he hCD hMoment
    hU hV hDiv hCurl hTube hA hMat hODE hvloc hSpeed hRawSum hRawCap hGrowth hInitial hK hΛ
    hrange hHorizon hCap hAbs
  have hGraph (i:Fin 2):=MaterialInitialStripGraphBounds.source_graph_bounds hρ hρmax hT hη hε
    (hg i) (hgD i) (hc i) (hsmall i) (hReal i) (hHigh i) (hg2 i) (hPe i) (hcPe i) (he i)
    (hCD i) (hMoment i) (hU i) (hV i) (hDiv i) (hCurl i) hA0 hR hηR hM0
    (fun τ ht=>hTube i τ (Ioo_subset_Icc_self ht)) (hA i) (hMat i) (hODE i)
    hδ hκ (hvloc i) (hSpeed i) hJ (hRawSum i) (hRawCap i) (hGrowth i) (hInitial i) hK hΛ
    (fun s hs=>⟨by linarith only [(hrange s hs).1,hδ],by
      have hTime:=mul_le_mul_of_nonneg_right (hSpeed i).le hs.1
      linarith only [(hrange s hs).2,hTime]⟩) hHorizon
  have hSum (i:Fin 2):Summable (fun m=>weight (κ-(Λ*η^2)*s-δ) 1 m*
      ‖coefficients (weight ρ 1) (g i s) m‖):=
    (WienerNormalRemainder.summable_lower (k:=1) (hGraph i s hs).2.2.1).1
  have hDiff:Summable (fun m=>weight (κ-(Λ*η^2)*s-δ) 1 m*
      ‖coefficients (weight ρ 1) (g 0 s-g 1 s) m‖):=by
    rw [WienerLogDifference.coefficients_sub]
    exact (RadialExteriorMonomialBounds.sub_bound (hSum 0) (hSum 1)).1
  have hStatic:=SameCenteredAllDerivativeComparison.bounds_of_ae_charts hρ.le (hrange s hs).1 ha Γ
    b₁ b₂ b x hfar (g 0 s) (g 1 s)
    ((hsmall 0 s hs).trans (by norm_num)) ((hsmall 1 s hs).trans (by norm_num))
    (hHigh 0 s hs) (hReal 0 s hs) (hHigh 1 s hs) (hReal 1 s hs) hDiff hν₁ hν₂ n
  have hDynamic:=hCompare.2.2.2.2.2 hStart s hs
  refine ⟨hStatic.1,hStatic.2.1,hStatic.2.2.1,hStatic.2.2.2,?_⟩
  exact hStatic.2.2.2.trans (mul_le_mul_of_nonneg_left hDynamic (by
    unfold SameCenteredAllDerivativeBounds.derivativeConstant
    positivity))

end EulerLean.Patch.MaterialSelfFieldAllOrders
