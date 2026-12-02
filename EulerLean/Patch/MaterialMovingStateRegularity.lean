import EulerLean.Patch.MaterialClosedDiskForcing
import EulerLean.Patch.WienerMovingDifferenceContinuity

/-!
# Actual corrected-state regularity below moving available strips

Source PDF86--87. Actual original compact-tube forcing gives full order1
summability and a sharp bound at every available strip <=1/4. Its true
inverse gain and weighted addition give corrected-state summability and
cap BEFORE any moving-norm continuity is used. The original coefficient
path and physical forcing give genuine coefficient continuity.

A fixed positive gap on an arbitrary compact subinterval then supplies
both order1/order2 sums, norm continuity and interval integrability by
actual analytic tails. The available strip need not be continuous and
the target may exceed the base coefficient model. No contour ODE,
material-Jacobian bound, higher norm, energy or norm-regularity oracle is
input. This does not assert a positive gap at an initial equality point.
-/

noncomputable section
namespace EulerLean.Patch.MaterialMovingStateRegularity
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier MaterialCorrectedDynamics
open scoped Topology
local notation "E"=>Space ℤ

section Continuity
variable {ρ η ε T:ℝ} (hη:0<η) {g:ℝ→E} {c:ℝ→Plane} {μ:ℝ→Plane→ℝ}
variable (hg:ContinuousOn g (Icc 0 T)) (hc:ContinuousOn c (Icc 0 T))
variable (hMoment:∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ τ x • x) volume ∧
  MaterialDiskForcingTime.firstMoment μ τ=c (τ/η^2))
variable {Pe:ℝ×Plane→ℝ} (hPe:ContDiff ℝ (⊤:ℕ∞) Pe) {V:ℝ→Plane→Plane}
variable (he:∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (2*η),
  StreamTestDerivatives.streamTest Pe (η^2*s,x)=V (η^2*s) x)
include hη hg hc hMoment hPe he

/-- Literal corrected coefficients are continuous from the actual physical extension. -/
theorem continuous_coefficients (m:ℤ):
    ContinuousOn (fun s=>state ρ η ε g V μ s m) (Icc 0 T):=by
  have hForce:=MaterialForcingAC.continuousOn_forcing hη hc hMoment hPe he
  have hRaw:=((coefficientCLM (weight ρ 1) m).continuous.comp_continuousOn hg)
  have hInv:ContinuousOn (fun t=>inverse ε (MaterialDiskForcingTime.forcing η V μ t) m) (Icc 0 T):=by
    by_cases hm:2≤|(m:ℝ)|
    · simpa only [inverse,if_pos hm] using (hForce m).div_const (frequency ε m)
    · simpa only [inverse,if_neg hm] using (continuousOn_const:ContinuousOn (fun _:ℝ=>(0:ℂ)) (Icc 0 T))
  exact hRaw.add hInv
end Continuity

section Source
variable {ρ η ε T:ℝ} (hT:0<T) (hη:0<η) (hε:ε^2=1)
variable {g:ℝ→E} {c:ℝ→Plane} {μ:ℝ→Plane→ℝ}
variable (hg:ContinuousOn g (Icc 0 T)) (hc:ContinuousOn c (Icc 0 T))
variable (hMoment:∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ τ x • x) volume ∧
  MaterialDiskForcingTime.firstMoment μ τ=c (τ/η^2))
variable {Pe:ℝ×Plane→ℝ} (hPe:ContDiff ℝ (⊤:ℕ∞) Pe) {V:ℝ→Plane→Plane}
variable (he:∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (2*η),
  StreamTestDerivatives.streamTest Pe (η^2*s,x)=V (η^2*s) x)
variable {U:Set (ℝ×Plane)} (hU:IsOpen U) (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
variable (hDiv:∀p∈U,PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
variable (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
variable {R A:ℝ} (hR:0<R) (hηR:η≤R/4)
variable (hTube:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.closedBall (0:Plane) R,
  (τ,MaterialDiskForcingTime.firstMoment μ τ+z)∈U)
variable (hA:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖fderiv ℝ (V τ) (MaterialDiskForcingTime.firstMoment μ τ+z)‖≤A)
include hT hη hε hc hMoment hPe he hU hV hDiv hCurl hR hηR hTube hA

/-- Genuine available-strip summability precedes the sharp corrected-state bound. -/
theorem available_bound {σ eStop s:ℝ} (hσ:σ≤1/4) (hs:s∈Icc (0:ℝ) T)
    (hRawSum:Summable (fun m=>weight σ 1 m*‖coefficients (weight ρ 1) (g s) m‖))
    (hRawBound:wienerNorm σ 1 (coefficients (weight ρ 1) (g s))≤eStop):
    Summable (fun m=>weight σ 1 m*‖state ρ η ε g V μ s m‖) ∧
      wienerNorm σ 1 (state ρ η ε g V μ s)≤eStop+16*DiskForcingCoefficients.boundConstant*A*η^2:=by
  have hf:=MaterialClosedDiskForcing.forcing_bound hT hη hc hMoment hPe he hU hV hDiv hCurl hR hηR hTube hA hσ s hs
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

include hg in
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
    available_bound hT hη hε hc hMoment hPe he hU hV hDiv hCurl hR hηR hTube hA
      (hσ s hs) (hsub hs) (hRawSum s hs) (hRawBound s hs)
  have hCoeff:=continuous_coefficients hη hg hc hMoment hPe he (ρ:=ρ) (ε:=ε)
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
end EulerLean.Patch.MaterialMovingStateRegularity
