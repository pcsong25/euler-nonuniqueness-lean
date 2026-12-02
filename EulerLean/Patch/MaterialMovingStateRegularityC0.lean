import EulerLean.Patch.MaterialDiskForcingC0
import EulerLean.Patch.MaterialCorrectedDynamics
import EulerLean.Patch.WienerMovingDifferenceContinuity

/-!
# Actual corrected-state moving-strip regularity from original C0 data

Source PDF pp.86--87. Reuse the LITERAL original state and remainder,
with the SAME physical tag and clock t=eta^2*s. Original RLF/exact transport,
initial L1/Top/unit mass and an honest own-centroid carrier give actual
weighted first integrability and centroid continuity. Closed joint C0 of
V and genuine per-time spatial domain/derivative/div-curl/ball/sphere data
derive actual forcing coefficient continuity, weighted summability and cap.
No Pe, temporal infinity, force jet or forcing-membership oracle is used.

The raw chart path's actual C0 and its honest available-strip SUM/cap are
inputs from the actual local construction/provisional bound. Positive
inverse gain and addition derive corrected SUM/cap BEFORE moving-norm
continuity. A fixed positive analytic gap then gives order-one/order-two
sums, continuity and interval integrability by existing actual tail proofs.
No corrected-state moving norm, energy law or continuation is assumed.
The available strip need not be continuous; no positive gap is asserted
at an initial equality point.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialMovingStateRegularityC0
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier MaterialCorrectedDynamics
open scoped Topology
local notation "E"=>Space ℤ

section Source
variable {ρ η ε T:ℝ} (hη:0<η) (hε:ε^2=1)
variable {g:ℝ→E} (hg:ContinuousOn g (Icc 0 T))
variable {u X Y:ℝ→Plane→Plane}
variable (hflow:Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T) u X Y)
variable {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ}
variable (htransport:Flow.ExactTransportOn (η^2*T) μ μ₀ X)
variable (h1:MemLp μ₀ 1 volume) (hTop:MemLp μ₀ ⊤ volume) (hmass:(∫x:Plane,μ₀ x)=1)
variable {R Rtag A:ℝ} (hR:0<R) (hRtag:0≤Rtag) (hηR:η≤R/4)
variable (hCarrier:∀t∈Icc (0:ℝ) (η^2*T),∀ᵐx∂(volume:Measure Plane),
  x∉Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rtag→μ t x=0)
variable {V:ℝ→Plane→Plane}
variable (hV:ContinuousOn (Function.uncurry V) (Icc (0:ℝ) (η^2*T) ×ˢ univ))
variable {U:ℝ→Set Plane} (hU:∀t∈Icc (0:ℝ) (η^2*T),IsOpen (U t))
variable (hDV:∀t∈Icc (0:ℝ) (η^2*T),DifferentiableOn ℝ (V t) (U t))
variable (hDiv:∀t∈Icc (0:ℝ) (η^2*T),∀x∈U t,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
variable (hCurl:∀t∈Icc (0:ℝ) (η^2*T),∀x∈U t,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
variable (hBall:∀t∈Icc (0:ℝ) (η^2*T),Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) R⊆U t)
variable (hA:∀t∈Icc (0:ℝ) (η^2*T),∀x∈Metric.sphere (MaterialDiskForcingTime.firstMoment μ t) R,
  ‖fderiv ℝ (V t) x‖≤A)
include hη hflow htransport h1 hTop hmass hR hRtag hηR hCarrier hV hU hDV hDiv hCurl hBall hA

private theorem forcing_data:
    (∀m:ℤ,ContinuousOn (fun s=>MaterialDiskForcingTime.forcing η V μ s m) (Icc (0:ℝ) T)) ∧
      ∀σ≤1/4,∀s∈Icc (0:ℝ) T,
        Summable (fun m=>weight σ 1 m*‖MaterialDiskForcingTime.forcing η V μ s m‖) ∧
        wienerNorm σ 1 (MaterialDiskForcingTime.forcing η V μ s)≤
          (4*DiskForcingCoefficients.boundConstant)*A*η^2:=by
  have hData:=MaterialDiskForcingC0.properties hη hR hRtag hηR hflow htransport h1 hTop hmass
    hCarrier hV hU hDV hDiv hCurl hBall hA
  have hTime(s:ℝ)(hs:s∈Icc (0:ℝ) T):η^2*s∈Icc (0:ℝ) (η^2*T):=
    ⟨mul_nonneg (sq_nonneg η) hs.1,mul_le_mul_of_nonneg_left hs.2 (sq_nonneg η)⟩
  have hClock(s:ℝ):(η^2*s)/η^2=s:=mul_div_cancel_left₀ s (pow_ne_zero 2 hη.ne')
  constructor
  · intro m
    have hh:=(hData.2.2.1 m).comp (continuous_const.mul continuous_id).continuousOn hTime
    simpa only [Function.comp_def,Pi.mul_apply,id_eq,hClock] using hh
  · intro σ hσ s hs
    simpa only [hClock] using hData.2.2.2 σ hσ (η^2*s) (hTime s hs)

include hg in
/-- Literal corrected coefficients are C0 from SAME actual physical transport and field. -/
theorem continuous_coefficients (m:ℤ):
    ContinuousOn (fun s=>state ρ η ε g V μ s m) (Icc 0 T):=by
  have hForce:=(forcing_data hη hflow htransport h1 hTop hmass hR hRtag hηR hCarrier
    hV hU hDV hDiv hCurl hBall hA).1
  have hRaw:=((coefficientCLM (weight ρ 1) m).continuous.comp_continuousOn hg)
  have hInv:ContinuousOn (fun t=>inverse ε (MaterialDiskForcingTime.forcing η V μ t) m) (Icc 0 T):=by
    by_cases hm:2≤|(m:ℝ)|
    · simpa only [inverse,if_pos hm] using (hForce m).div_const (frequency ε m)
    · simpa only [inverse,if_neg hm] using (continuousOn_const:ContinuousOn (fun _:ℝ=>(0:ℂ)) (Icc 0 T))
  exact hRaw.add hInv

include hε in
/-- Actual forcing SUM and inverse gain precede the SAME corrected available cap. -/
theorem available_bound {σ eStop s:ℝ} (hσ:σ≤1/4) (hs:s∈Icc (0:ℝ) T)
    (hRawSum:Summable (fun m=>weight σ 1 m*‖coefficients (weight ρ 1) (g s) m‖))
    (hRawBound:wienerNorm σ 1 (coefficients (weight ρ 1) (g s))≤eStop):
    Summable (fun m=>weight σ 1 m*‖state ρ η ε g V μ s m‖) ∧
      wienerNorm σ 1 (state ρ η ε g V μ s)≤eStop+16*DiskForcingCoefficients.boundConstant*A*η^2:=by
  have hf:=(forcing_data hη hflow htransport h1 hTop hmass hR hRtag hηR hCarrier
    hV hU hDV hDiv hCurl hBall hA).2 σ hσ s hs
  have hi:=inverse_gain hε (MaterialDiskForcingTime.forcing η V μ s) hf.1
  have hI:wienerNorm σ 1 (inverse ε (MaterialDiskForcingTime.forcing η V μ s))≤
      4*wienerNorm σ 1 (MaterialDiskForcingTime.forcing η V μ s):=by
    linarith only [hi.2.2,RegularLogRemainderDifference.wienerNorm_nonneg σ 2 (inverse ε (MaterialDiskForcingTime.forcing η V μ s))]
  have hSum:=WienerLogDifference.weighted_add (weight σ 1) (fun m=>(weight_pos σ 1 m).le)
    (coefficients (weight ρ 1) (g s)) (inverse ε (MaterialDiskForcingTime.forcing η V μ s)) hRawSum hi.1
  refine ⟨hSum.1,hSum.2.trans ?_⟩
  change wienerNorm σ 1 (coefficients (weight ρ 1) (g s))+
    wienerNorm σ 1 (inverse ε (MaterialDiskForcingTime.forcing η V μ s))≤_
  have hF:=mul_le_mul_of_nonneg_left hf.2 (by norm_num : (0:ℝ)≤4)
  linarith only [hRawBound,hI,hF]

include hε hg in
/-- Actual lower moving norms and both temporal integrabilities on the same compact interval. -/
theorem source_regularity {a b δ eStop:ℝ} (hA0:0≤A) (hStop:0≤eStop) (hδ:0<δ)
    (hsub:uIcc a b⊆Icc (0:ℝ) T) {σ r:ℝ→ℝ}
    (hσ:∀s∈uIcc a b,σ s≤1/4)
    (hRawSum:∀s∈uIcc a b,Summable (fun m=>weight (σ s) 1 m*‖coefficients (weight ρ 1) (g s) m‖))
    (hRawBound:∀s∈uIcc a b,wienerNorm (σ s) 1 (coefficients (weight ρ 1) (g s))≤eStop)
    (hr:ContinuousOn r (uIcc a b)) (hGap:∀s∈uIcc a b,r s+δ≤σ s):
    (∀s∈uIcc a b,Summable (fun m=>weight (r s) 1 m*‖state ρ η ε g V μ s m‖) ∧
      Summable (fun m=>weight (r s) 2 m*‖state ρ η ε g V μ s m‖)) ∧
      ContinuousOn (fun s=>wienerNorm (r s) 1 (state ρ η ε g V μ s)) (uIcc a b) ∧
      ContinuousOn (fun s=>wienerNorm (r s) 2 (state ρ η ε g V μ s)) (uIcc a b) ∧
      IntervalIntegrable (fun s=>wienerNorm (r s) 1 (state ρ η ε g V μ s)) volume a b ∧
      IntervalIntegrable (fun s=>wienerNorm (r s) 2 (state ρ η ε g V μ s)) volume a b:=by
  let M:=eStop+16*DiskForcingCoefficients.boundConstant*A*η^2
  have hM:0≤M:=by have hC:=DiskForcingCoefficients.boundConstant_pos.le;dsimp only [M];positivity
  have hPoint (s:ℝ) (hs:s∈uIcc a b):=
    available_bound hη hε hflow htransport h1 hTop hmass hR hRtag hηR hCarrier
      hV hU hDV hDiv hCurl hBall hA
      (hσ s hs) (hsub hs) (hRawSum s hs) (hRawBound s hs)
  have hCoeff:=continuous_coefficients hη hg hflow htransport h1 hTop hmass hR hRtag hηR hCarrier
    hV hU hDV hDiv hCurl hBall hA (ρ:=ρ) (ε:=ε)
  have hh:=WienerMovingDifferenceContinuity.continuous_norms (α:=uIcc a b) hδ
    (σ:=fun s=>σ s) (r:=fun s=>r s) (f:=fun s=>state ρ η ε g V μ s) (g:=fun _=>(0:ℤ→ℂ))
    (fun s=>(hPoint s s.property).1) (fun _=>by simp)
    (fun s=>(hPoint s s.property).2) (fun _=>by simpa only [wienerNorm,Pi.zero_apply,norm_zero,mul_zero,tsum_zero] using hM)
    (fun m=>(hCoeff m).mono hsub |>.domRestrict) (fun _=>continuous_const) hr.domRestrict (fun s=>hGap s s.property)
  have h1:ContinuousOn (fun s=>wienerNorm (r s) 1 (state ρ η ε g V μ s)) (uIcc a b):=by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun s:uIcc a b=>wienerNorm (r s) 1 (state ρ η ε g V μ s))
    simpa only [sub_zero] using hh.2.1
  have h2:ContinuousOn (fun s=>wienerNorm (r s) 2 (state ρ η ε g V μ s)) (uIcc a b):=by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun s:uIcc a b=>wienerNorm (r s) 2 (state ρ η ε g V μ s))
    simpa only [sub_zero] using hh.2.2
  exact ⟨fun s hs=>by simpa only [sub_zero] using hh.1 ⟨s,hs⟩,h1,h2,h1.intervalIntegrable,h2.intervalIntegrable⟩
end Source
end EulerLean.Patch.MaterialMovingStateRegularityC0
