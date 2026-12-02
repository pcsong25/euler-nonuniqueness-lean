/-
Global-clock comparison of PROVIDED actual analytic original-equation paths,
source PDF27 (3.17), PDF87--88. The available strip is exactly kappa-Lambda*sigma
on the WHOLE physical interval. True weighted sums and the actual large-strip
caps are prior absolute-continuation outputs, not slow local-growth inputs.
The stored smaller-radius norm bound follows from those same sums. Actual CLOSED spatial-Jacobian C0 derives Delta continuity/integrability
on the FULL original offset ball. Static harmonic estimates use a CLOSED
half-ball strictly INSIDE the spatially smooth OPEN full ball before
comparison. The eta² clock change gives ALL physical subinterval increments
and the literal upper-right quotient bound at every time before the endpoint.
Delta is the original spatial gradient difference at the actual first moments.
This intermediate consumer retains actual path/ODE/cap inputs; a source-only
wrapper must obtain them from the proved global continuation and regularity
constructors, and no PDE certificate is added as a structure field.
-/
import EulerLean.Patch.WienerMovingSourceComparison
import EulerLean.Patch.TranslatedGradientDifferenceC0
import EulerLean.Patch.MaterialDiskForcingTime
import EulerLean.Foundation.UpperRightSlopeFromIntegral
import EulerLean.Foundation.ContinuousIntegratedGronwall

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.WienerGlobalPhysicalComparisonC0
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier
open scoped Topology
local notation "E"=>Space ℤ

theorem comparison {ρ η ε T R A κ J Λ δ:ℝ}
    (hρ:0<ρ) (hρmax:ρ≤1/4) (hη:0<η) (hη1:η≤1) (hε:ε^2=1) (hT:0<T)
    (hR:0<R) (hηR:η≤R/8) (hA0:0≤A) (hJ:0≤J) (hδ:0<δ) (hΛ:0≤Λ)
    {g:Fin 2→ℝ→E} {c:Fin 2→ℝ→Plane} {μ:Fin 2→ℝ→Plane→ℝ}
    {V:Fin 2→ℝ→Plane→Plane}
    (hg:∀i,ContinuousOn (g i) (Icc 0 T)) (hgD:∀i,ContDiffOn ℝ 1 (g i) (Ioo 0 T))
    (hc:∀i,ContinuousOn (c i) (Icc 0 T))
    (hReal:∀i,∀s∈Icc (0:ℝ) T,WienerReality.reality (g i s)=g i s)
    (hHigh:∀i,∀s∈Icc (0:ℝ) T,WienerProjections.low (g i s)=0)
    (hg2:∀i,∀s∈Icc (0:ℝ) T,Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (g i s) m‖))
    (hMoment:∀i,∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ i τ x • x) volume ∧
      MaterialDiskForcingTime.firstMoment (μ i) τ=c i (τ/η^2))
    (hSlice:∀i,∀τ∈Icc (0:ℝ) (η^2*T),ContDiffOn ℝ (⊤:ℕ∞) (V i τ)
      (Metric.ball (MaterialDiskForcingTime.firstMoment (μ i) τ) R))
    (hJac:∀i,ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (V i p.1) p.2)
      {p:ℝ×Plane | p.1∈Icc (0:ℝ) (η^2*T) ∧
        p.2∈Metric.closedBall (MaterialDiskForcingTime.firstMoment (μ i) p.1) R})
    (hDiv:∀i,∀τ∈Icc (0:ℝ) (η^2*T),∀x∈Metric.ball (MaterialDiskForcingTime.firstMoment (μ i) τ) R,
      PlanarDivCurl.divergenceMap (fderiv ℝ (V i τ) x)=0)
    (hCurl:∀i,∀τ∈Icc (0:ℝ) (η^2*T),∀x∈Metric.ball (MaterialDiskForcingTime.firstMoment (μ i) τ) R,
      PlanarConvection.curlMap (fderiv ℝ (V i τ) x)=0)
    (hA:∀i,∀τ∈Ioo (0:ℝ) (η^2*T),∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment (μ i) τ) R,
      ‖fderiv ℝ (V i τ) x‖≤A)
    (hODE:∀i,∀s∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun t=>coefficients (weight ρ 1) (g i t) m)
      (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (g i s)) m+
        ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (g i s) m+
        WienerSourceNormalRate.forcing hρ.le η (V i (η^2*s)) (c i s) (g i s) m else 0) s)
    (hrange:∀s∈Icc (0:ℝ) T,0≤κ-(Λ*η^2)*s-δ ∧ρ≤κ-(Λ*η^2)*s ∧κ-(Λ*η^2)*s≤1/4)
    (hBigSum:∀i,∀s∈Icc (0:ℝ) T,Summable (fun m=>weight (κ-(Λ*η^2)*s) 1 m*
      ‖coefficients (weight ρ 1) (g i s) m‖))
    (hBigCap:∀i,∀s∈Icc (0:ℝ) T,wienerNorm (κ-(Λ*η^2)*s) 1
      (coefficients (weight ρ 1) (g i s))≤J*η^2)
    (hSmall:J*η^2≤1/64)
    (hAbs:WienerDifferenceRadiusBounds.boundConstant A J δ≤(2/3:ℝ)*Λ):
    let Δ:=TranslatedGradientDifference.norm R (V 0) (V 1)
      (MaterialDiskForcingTime.firstMoment (μ 0)) (MaterialDiskForcingTime.firstMoment (μ 1))
    let D:=fun τ=>wienerNorm (κ-Λ*τ-δ) 1
      (coefficients (weight ρ 1) (g 0 (τ/η^2)-g 1 (τ/η^2)))
    let C:=WienerDifferenceRadiusBounds.boundConstant A J δ
    ContinuousOn Δ (Icc 0 (η^2*T)) ∧ IntervalIntegrable Δ volume 0 (η^2*T) ∧
      ContinuousOn D (Icc 0 (η^2*T)) ∧
      (∀a∈Icc (0:ℝ) (η^2*T),∀b∈Icc a (η^2*T),D b≤D a+C*(∫s in a..b,D s+Δ s)) ∧
      (∀τ∈Ico (0:ℝ) (η^2*T),∀e>0,
        ∀ᶠh:ℝ in 𝓝[>] 0,(D (τ+h)-D τ)/h≤C*(D τ+Δ τ)+e) ∧
      (∀τ∈Icc (0:ℝ) (η^2*T),D τ≤(D 0+C*(∫s in 0..τ,Δ s))*Real.exp (C*τ)) ∧
      (g 0 0=g 1 0→∀τ∈Icc (0:ℝ) (η^2*T),D τ≤C*(∫s in 0..τ,Δ s)*Real.exp (C*τ)):=by
  have hNorm (i:Fin 2) (s:ℝ) (hs:s∈Icc (0:ℝ) T):‖g i s‖≤1/64:=by
    rw [norm_eq_wienerNorm ρ 1]
    apply le_trans ?_ ((hBigCap i s hs).trans hSmall)
    apply Summable.tsum_le_tsum (fun m=>mul_le_mul_of_nonneg_right
      (WienerRadiusRestriction.weight_mono (hrange s hs).2.1 1 m) (norm_nonneg _))
      (summable_coefficients (weight_pos ρ 1) (g i s)) (hBigSum i s hs)
  have hCenter (i:Fin 2) (s:ℝ) (hs:s∈Icc (0:ℝ) T):
      MaterialDiskForcingTime.firstMoment (μ i) (η^2*s)=c i s:=by
    have ht:η^2*s∈Icc (0:ℝ) (η^2*T):=
      ⟨mul_nonneg (sq_nonneg η) hs.1,mul_le_mul_of_nonneg_left hs.2 (sq_nonneg η)⟩
    simpa only [mul_div_cancel_left₀ s (pow_ne_zero 2 hη.ne')] using (hMoment i (η^2*s) ht).2
  have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) T):η^2*s∈Icc (0:ℝ) (η^2*T):=
    ⟨mul_nonneg (sq_nonneg η) hs.1,mul_le_mul_of_nonneg_left hs.2 (sq_nonneg η)⟩
  let V₀:Fin 2→ℝ→Plane→Plane:=fun i s=>V i (η^2*s)
  let S:Fin 2→ℝ→Set Plane:=fun i s=>Metric.ball (c i s) R
  have hJacCore (i:Fin 2):ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (V₀ i p.1) p.2)
      {p:ℝ×Plane | p.1∈Icc (0:ℝ) T ∧ p.2∈Metric.closedBall (c i p.1) R}:=by
    apply (hJac i).comp
      (show ContinuousOn (fun p:ℝ×Plane=>(η^2*p.1,p.2)) _ from
        ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn)
    intro p hp
    exact ⟨hTime p.1 hp.1,by simpa only [hCenter i p.1 hp.1] using hp.2⟩
  have hDelta:=TranslatedGradientDifferenceC0.properties hT.le hR (hc 0) (hc 1)
    (hJacCore 0) (hJacCore 1)
  have hS (i:Fin 2) (s:ℝ) (_hs:s∈Ioo (0:ℝ) T):IsOpen (S i s):=Metric.isOpen_ball
  have hdV (i:Fin 2) (s:ℝ) (hs:s∈Ioo (0:ℝ) T):DifferentiableOn ℝ (V₀ i s) (S i s):=by
    have hh:=(hSlice i (η^2*s) (hTime s (Ioo_subset_Icc_self hs))).differentiableOn (by simp)
    simpa only [hCenter i s (Ioo_subset_Icc_self hs)] using hh
  have hD (i:Fin 2) (s:ℝ) (hs:s∈Ioo (0:ℝ) T) (x:Plane) (hx:x∈S i s):
      PlanarDivCurl.divergenceMap (fderiv ℝ (V₀ i s) x)=0:=by
    apply hDiv i (η^2*s) (hTime s (Ioo_subset_Icc_self hs)) x
    simpa only [hCenter i s (Ioo_subset_Icc_self hs)] using hx
  have hC (i:Fin 2) (s:ℝ) (hs:s∈Ioo (0:ℝ) T) (x:Plane) (hx:x∈S i s):
      PlanarConvection.curlMap (fderiv ℝ (V₀ i s) x)=0:=by
    apply hCurl i (η^2*s) (hTime s (Ioo_subset_Icc_self hs)) x
    simpa only [hCenter i s (Ioo_subset_Icc_self hs)] using hx
  have hHalf (i:Fin 2) (s:ℝ) (_hs:s∈Ioo (0:ℝ) T):
      Metric.closedBall (c i s) (R/2)⊆S i s:=Metric.closedBall_subset_ball (by linarith only [hR])
  have hAB (i:Fin 2) (s:ℝ) (hs:s∈Ioo (0:ℝ) T) (x:Plane) (hx:x∈Metric.sphere (c i s) (R/2)):
      ‖fderiv ℝ (V₀ i s) x‖≤A:=by
    apply hA i (η^2*s)
      ⟨mul_pos (sq_pos_of_pos hη) hs.1,mul_lt_mul_of_pos_left hs.2 (sq_pos_of_pos hη)⟩ x
    rw [hCenter i s (Ioo_subset_Icc_self hs)]
    exact Metric.closedBall_subset_closedBall (by linarith only [hR]) (Metric.sphere_subset_closedBall hx)
  have hRaw:=WienerMovingSourceComparison.source_comparison hρ.le hρmax hη (half_pos hR)
    (by linarith only [hηR]:η≤(R/2)/4) (hgD 0) (hgD 1) (hNorm 0) (hNorm 1)
    (fun s hs=>hHigh 0 s (Ioo_subset_Icc_self hs)) (fun s hs=>hHigh 1 s (Ioo_subset_Icc_self hs))
    (fun s hs=>hReal 0 s (Ioo_subset_Icc_self hs)) (fun s hs=>hReal 1 s (Ioo_subset_Icc_self hs))
    (fun s hs=>hg2 0 s (Ioo_subset_Icc_self hs)) (fun s hs=>hg2 1 s (Ioo_subset_Icc_self hs))
    (hS 0) (hS 1) (hdV 0) (hdV 1) (hD 0) (hC 0) (hD 1) (hC 1)
    (hHalf 0) (hHalf 1) (hAB 0) (hAB 1) (hODE 0) (hODE 1) hT.le (hg 0) (hg 1)
    hA0 hJ hδ hε hη1 (mul_nonneg hΛ (sq_nonneg η)) (fun _ _=>le_rfl)
    (fun s hs z hz=>(hDelta.1 s (Ioo_subset_Icc_self hs)).2 z
      (Metric.closedBall_subset_closedBall (by linarith only [hR]) (Metric.sphere_subset_closedBall hz)))
    hDelta.2.2 hrange (hBigSum 0) (hBigSum 1) (hBigCap 0) (hBigCap 1) hSmall
    (by nlinarith only [mul_le_mul_of_nonneg_right hAbs (sq_nonneg η)])
  dsimp only at hRaw ⊢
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
    hRaw.1 hDelta.2.1 hObservation hRaw.2.2.2.1
  dsimp only at hChange
  have hWeight (t:ℝ):κ-(Λ*η^2)*(t/η^2)-δ=κ-Λ*t-δ:=by
    rw [mul_assoc,hClock]
  simp only [hWeight] at hChange
  let C:=WienerDifferenceRadiusBounds.boundConstant A J δ
  let Dp:=fun τ=>wienerNorm (κ-Λ*τ-δ) 1
    (coefficients (weight ρ 1) (g 0 (τ/η^2)-g 1 (τ/η^2)))
  let Δp:=TranslatedGradientDifference.norm R (V 0) (V 1)
    (MaterialDiskForcingTime.firstMoment (μ 0)) (MaterialDiskForcingTime.firstMoment (μ 1))
  have hC:0≤C:=zero_le_one.trans (WienerDifferenceRadiusBounds.one_le_boundConstant hA0 hJ hδ)
  have hHI:0≤η^2*T:=mul_nonneg (sq_nonneg η) hT.le
  have hDeltaI:IntervalIntegrable Δp volume 0 (η^2*T):=hChange.2.1.intervalIntegrable_of_Icc hHI
  have hIntegral:∀τ∈Icc (0:ℝ) (η^2*T),Dp τ≤Dp 0+∫s in 0..τ,C*Dp s+C*Δp s:=by
    intro τ ht
    simpa only [←mul_add,intervalIntegral.integral_const_mul] using
      hChange.2.2.1 0 ⟨le_rfl,hHI⟩ τ ht
  have hGronwall:=ContinuousIntegratedGronwall.bound hHI hC hChange.1 (hDeltaI.const_mul C)
    (Eventually.of_forall (fun _=>mul_nonneg hC ENNReal.toReal_nonneg)) hIntegral
  have hBound:∀τ∈Icc (0:ℝ) (η^2*T),Dp τ≤(Dp 0+C*(∫s in 0..τ,Δp s))*Real.exp (C*τ):=by
    simpa only [intervalIntegral.integral_const_mul] using hGronwall
  refine ⟨hChange.2.1,hDeltaI,hChange.1,hChange.2.2.1,hChange.2.2.2,hBound,?_⟩
  intro hStart τ ht
  have hh:=hBound τ ht
  simpa only [Dp,hStart,zero_div,sub_self,coefficients,wienerNorm,lp.coeFn_zero,
    Pi.zero_apply,norm_zero,mul_zero,tsum_zero,zero_add] using hh

end EulerLean.Patch.WienerGlobalPhysicalComparisonC0
