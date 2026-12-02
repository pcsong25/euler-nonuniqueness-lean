/-
Local initial-strip source comparison in ORIGINAL physical time, source
PDF27 (3.17) and PDF87--88. Actual two source paths first derive their graph
caps and ALL-subinterval integral inequality through the initial-strip
bootstrap. The positive eta² clock change cancels eta² in the rate.
The exterior difference uses the ORIGINAL physical fields at their literal
actual first moments, with genuine continuity and temporal integrability
before the upper-right quotient estimate. No derivative of Delta, energy
inequality, comparison cap or Dini bound is input. This local-path corollary
retains the construction-growth hypotheses of InitialStripComparison;
global continuation does not itself imply those local slow-growth inputs.
The generic clock-change helper also applies directly to a global proved
ALL-subinterval comparison. No endpoint-T right jet is asserted.
-/
import EulerLean.Patch.MaterialInitialStripComparison
import EulerLean.Foundation.UpperRightSlopeFromIntegral

noncomputable section
namespace EulerLean.Patch.MaterialInitialStripDiniComparison
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier
open scoped Topology
local notation "E"=>Space ℤ

theorem source_dini_comparison {ρ η ε T R A M κ J K Λ δ:ℝ}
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
    let Δ:=TranslatedGradientDifference.norm R (V 0) (V 1)
      (MaterialDiskForcingTime.firstMoment (μ 0)) (MaterialDiskForcingTime.firstMoment (μ 1))
    let D:=fun τ=>wienerNorm (κ-Λ*τ-δ) 1
      (coefficients (weight ρ 1) (g 0 (τ/η^2)-g 1 (τ/η^2)))
    let C:=WienerDifferenceRadiusBounds.boundConstant A (K+16*DiskForcingCoefficients.boundConstant*A) δ
    ContinuousOn Δ (Icc 0 (η^2*T)) ∧ IntervalIntegrable Δ volume 0 (η^2*T) ∧
      ContinuousOn D (Icc 0 (η^2*T)) ∧
      (∀a∈Icc (0:ℝ) (η^2*T),∀b∈Icc a (η^2*T),D b≤D a+C*(∫s in a..b,D s+Δ s)) ∧
      (∀τ∈Ico (0:ℝ) (η^2*T),∀e>0,
        ∀ᶠh:ℝ in 𝓝[>] 0,(D (τ+h)-D τ)/h≤C*(D τ+Δ τ)+e):=by
  have hResult:=MaterialInitialStripComparison.source_comparison hρ hρmax hη hη1 hε hT
    hR hηR hA0 hM0 hJ hδ hκ hg hgD hc hsmall hReal hHigh hg2 hPe hcPe he hCD hMoment
    hU hV hDiv hCurl hTube hA hMat hODE hvloc hSpeed hRawSum hRawCap hGrowth hInitial
    hK hΛ hrange hHorizon hCap hAbs
  dsimp only at hResult ⊢
  have hClock (t:ℝ):η^2*(t/η^2)=t:=by field_simp
  have hObservation (t:ℝ) (ht:t∈Icc (0:ℝ) (η^2*T)):
      TranslatedGradientDifference.norm R (V 0) (V 1)
        (MaterialDiskForcingTime.firstMoment (μ 0)) (MaterialDiskForcingTime.firstMoment (μ 1)) t=
      TranslatedGradientDifference.norm R (fun s=>V 0 (η^2*s)) (fun s=>V 1 (η^2*s))
        (c 0) (c 1) (t/η^2):=by
    have hField:TranslatedGradientDifference.field (V 0) (V 1)
        (MaterialDiskForcingTime.firstMoment (μ 0)) (MaterialDiskForcingTime.firstMoment (μ 1)) t=
        TranslatedGradientDifference.field (fun s=>V 0 (η^2*s)) (fun s=>V 1 (η^2*s))
          (c 0) (c 1) (t/η^2):=by
      funext z
      change fderiv ℝ (V 0 t) (MaterialDiskForcingTime.firstMoment (μ 0) t+z)-
        fderiv ℝ (V 1 t) (MaterialDiskForcingTime.firstMoment (μ 1) t+z)=
        fderiv ℝ (V 0 (η^2*(t/η^2))) (c 0 (t/η^2)+z)-
        fderiv ℝ (V 1 (η^2*(t/η^2))) (c 1 (t/η^2)+z)
      rw [hClock,(hMoment 0 t ht).2,(hMoment 1 t ht).2]
    unfold TranslatedGradientDifference.norm
    rw [hField]
  have hChange:=UpperRightSlopeFromIntegral.positive_time_change (sq_pos_of_pos hη)
    hResult.2.2.1 hResult.1 hObservation hResult.2.2.2.1
  dsimp only at hChange
  have hWeight (t:ℝ):κ-(Λ*η^2)*(t/η^2)-δ=κ-Λ*t-δ:=by
    rw [mul_assoc,hClock]
  simp only [hWeight] at hChange
  exact ⟨hChange.2.1,hChange.2.1.intervalIntegrable_of_Icc (mul_nonneg (sq_nonneg η) hT.le),
    hChange.1,hChange.2.2.1,hChange.2.2.2⟩

end EulerLean.Patch.MaterialInitialStripDiniComparison
