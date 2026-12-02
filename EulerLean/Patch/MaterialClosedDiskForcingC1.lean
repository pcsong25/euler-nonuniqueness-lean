import EulerLean.Patch.MaterialDiskForcingTimeC1
import EulerLean.Patch.MaterialCorrectedDynamics
import EulerLean.Patch.WienerEndpointExtension
import EulerLean.Patch.WienerMovingDifferenceContinuity

/-!
# Actual closed material forcing and moving-state regularity at C1

Source PDF pp.86--87. SAME constructed graph identification gives genuine
original weighted first integrability BEFORE its centroid identity.
Actual first-time exterior/spatial-Jacobian regularity yields forcing AC
and coefficient continuity on the CLOSED interval. Static interior disk
bounds then extend through BOTH endpoints by finite positive sums.

Positive inverse gain and actual weighted addition give literal corrected
SUM/cap at EVERY available strip. Genuine coefficient continuity and a
fixed positive strip gap then derive moving order-one/order-two norms,
continuity and interval integrability on any closed subinterval.
No original centroid jet, force norm/AC, corrected moving norm, energy
law, endpoint exterior tube, joint time infinity or continuation is input.
The available strip need not be continuous; no positive gap is asserted
at the initial equality point.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialClosedDiskForcingC1
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier MaterialCorrectedDynamics
open scoped Topology
local notation "E"=>Space ℤ

section Source
variable {ρ η ε T:ℝ} (hρ:0<ρ) (hT:0<T) (hη:0<η) (hε:ε^2=1)
variable {g:ℝ→E} {c:ℝ→Plane} {μ:ℝ→Plane→ℝ}
variable (hg:ContinuousOn g (Icc 0 T)) (hc:ContinuousOn c (Icc 0 T))
variable (hsmall:∀s∈Icc (0:ℝ) T,‖g s‖≤1/1024)
variable (hReal:∀s∈Icc (0:ℝ) T,WienerReality.reality (g s)=g s)
variable (hHigh:∀s∈Icc (0:ℝ) T,WienerProjections.low (g s)=0)
variable {Pe:ℝ×Plane→ℝ} {K:Set Plane} (hK:IsCompact K)
variable (hsPe:∀τ∈Icc (0:ℝ) (η^2*T),∀x∉K,Pe (τ,x)=0)
variable (hPe:∀τ∈Icc (0:ℝ) (η^2*T),ContDiff ℝ (⊤:ℕ∞) (fun x=>Pe (τ,x)))
variable (hGPe:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fun x=>Pe (p.1,x)) p.2)
  (Icc (0:ℝ) (η^2*T) ×ˢ univ))
variable (hHPe:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fderiv ℝ (fun x=>Pe (p.1,x))) p.2)
  (Icc (0:ℝ) (η^2*T) ×ˢ univ))
variable (hCD:∀s∈Ioo (0:ℝ) T,HasDerivAt c (η • WienerCoreIntervalField.mean hρ.le η Pe g c s) s)
variable (hID:∀τ∈Icc (0:ℝ) (η^2*T),μ τ=ᵐ[volume] WienerPhysicalDensityFlow.density hρ.le 1 η g c τ)
variable {V:ℝ→Plane→Plane}
variable {U:Set (ℝ×Plane)} (hU:IsOpen U) (hVC:ContinuousOn (Function.uncurry V) (Icc (0:ℝ) (η^2*T) ×ˢ univ))
variable (hV:ContDiffOn ℝ 1 (Function.uncurry V) U)
variable (hG:ContDiffOn ℝ 1 (MaterialStreamHessian.spatialJacobian (Function.uncurry V)) U)
variable (hDiv:∀p∈U,PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
variable (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
variable {R A M:ℝ} (hR:0<R) (hηR:η≤R/4) (hM:0≤M)
variable (hTube:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.closedBall (0:Plane) R,
  (τ,MaterialDiskForcingTime.firstMoment μ τ+z)∈U)
variable (hA:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖fderiv ℝ (V τ) (MaterialDiskForcingTime.firstMoment μ τ+z)‖≤A)
variable (hMat:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖MaterialStreamHessian.materialJacobian (Function.uncurry V) (deriv (MaterialDiskForcingTime.firstMoment μ) τ)
    (τ,MaterialDiskForcingTime.firstMoment μ τ+z)‖≤M)
include hρ hT hη hg hc hsmall hReal hHigh
include hK hsPe hPe hGPe hHPe hCD hID hU hVC hV hG hDiv hCurl hR hηR hM hTube hA hMat

theorem forcing_bound {σ:ℝ} (hσ:σ≤1/4):
    ∀s∈Icc (0:ℝ) T,
      Summable (fun m=>weight σ 1 m*‖MaterialDiskForcingTime.forcing η V μ s m‖) ∧
      wienerNorm σ 1 (MaterialDiskForcingTime.forcing η V μ s)≤
        (4*DiskForcingCoefficients.boundConstant)*A*η^2 := by
  have hMoment:=(MaterialDiskForcingTimeC1.original_centroid hρ hT.le hη hg hc hsmall hReal hHigh
    hK hsPe hPe hGPe hHPe hCD hID).1
  have hForceAC:=MaterialDiskForcingTimeC1.forcing_coefficient_ac hρ hT.le hη hg hc hsmall hReal hHigh
    hK hsPe hPe hGPe hHPe hCD hID hT hU hVC hV hG hDiv hCurl hR hηR hσ hM hTube hA hMat
  have hCont (m:ℤ):ContinuousOn (fun s=>MaterialDiskForcingTime.forcing η V μ s m) (Icc 0 T):=
    (hForceAC m).1.continuousOn
  have hInterior (s:ℝ) (hs:s∈Ioo (0:ℝ) T):
      Summable (fun m=>weight σ 1 m*‖MaterialDiskForcingTime.forcing η V μ s m‖) ∧
      wienerNorm σ 1 (MaterialDiskForcingTime.forcing η V μ s)≤
        (4*DiskForcingCoefficients.boundConstant)*A*η^2 := by
    have ht:η^2*s∈Ioo (0:ℝ) (η^2*T):=
      ⟨mul_pos (sq_pos_of_pos hη) hs.1,mul_lt_mul_of_pos_left hs.2 (sq_pos_of_pos hη)⟩
    have hb:MaterialDiskForcingTime.firstMoment μ (η^2*s)=c s:=by
      simpa only [mul_div_cancel_left₀ s (pow_ne_zero 2 hη.ne')] using
        (hMoment (η^2*s) (Ioo_subset_Icc_self ht)).2
    let S:Set Plane:=(fun x:Plane=>(η^2*s,x)) ⁻¹' U
    have hS:IsOpen S:=hU.preimage (continuous_const.prodMk continuous_id)
    have hVs:ContDiffOn ℝ 1 (V (η^2*s)) S:=hV.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx=>hx)
    have hball:Metric.closedBall (c s) R⊆S:=by
      intro x hx
      have hz:x-c s∈Metric.closedBall (0:Plane) R:=by
        simpa only [Metric.mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero] using hx
      change (η^2*s,x)∈U
      simpa only [hb,add_sub_cancel] using hTube (η^2*s) ht (x-c s) hz
    have hBound:∀x∈Metric.sphere (c s) R,‖fderiv ℝ (V (η^2*s)) x‖≤A:=by
      intro x hx
      have hz:x-c s∈Metric.sphere (0:Plane) R:=by
        simpa only [Metric.mem_sphere,dist_zero_right,dist_eq_norm,sub_zero] using hx
      simpa only [hb,add_sub_cancel] using hA (η^2*s) ht (x-c s) hz
    have hh:=DiskExteriorForcing.forcing_properties hS (hVs.differentiableOn (by simp))
      (fun x hx=>hDiv (η^2*s,x) hx) (fun x hx=>hCurl (η^2*s,x) hx)
      hR hball hBound hη hηR hσ
    rw [MaterialDiskForcingTime.forcing_eq_selected hη hMoment V (Ioo_subset_Icc_self hs)]
    exact ⟨hh.1,hh.2.1⟩
  exact WienerEndpointExtension.closed_summability_bound hT 1
    (MaterialDiskForcingTime.forcing η V μ) hCont
    (fun s hs=>(hInterior s hs).1) (fun s hs=>(hInterior s hs).2)


include hε

theorem available_bound {σ eStop s:ℝ} (hσ:σ≤1/4) (hs:s∈Icc (0:ℝ) T)
    (hRawSum:Summable (fun m=>weight σ 1 m*‖coefficients (weight ρ 1) (g s) m‖))
    (hRawBound:wienerNorm σ 1 (coefficients (weight ρ 1) (g s))≤eStop):
    Summable (fun m=>weight σ 1 m*‖state ρ η ε g V μ s m‖) ∧
      wienerNorm σ 1 (state ρ η ε g V μ s)≤eStop+16*DiskForcingCoefficients.boundConstant*A*η^2:=by
  have hf:=forcing_bound hρ hT hη hg hc hsmall hReal hHigh hK hsPe hPe hGPe hHPe hCD hID
    hU hVC hV hG hDiv hCurl hR hηR hM hTube hA hMat hσ s hs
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
  let Mstate:=eStop+16*DiskForcingCoefficients.boundConstant*A*η^2
  have hMstate:0≤Mstate:=by have hC:=DiskForcingCoefficients.boundConstant_pos.le;dsimp only [Mstate];positivity
  have hPoint (s:ℝ) (hs:s∈uIcc a b):=
    available_bound hρ hT hη hε hg hc hsmall hReal hHigh hK hsPe hPe hGPe hHPe hCD hID
      hU hVC hV hG hDiv hCurl hR hηR hM hTube hA hMat
      (hσ s hs) (hsub hs) (hRawSum s hs) (hRawBound s hs)
  have hForceAC:=MaterialDiskForcingTimeC1.forcing_coefficient_ac hρ hT.le hη hg hc hsmall hReal hHigh
    hK hsPe hPe hGPe hHPe hCD hID hT hU hVC hV hG hDiv hCurl hR hηR (le_refl (1/4:ℝ)) hM hTube hA hMat
  have hCoeff (m:ℤ):ContinuousOn (fun s=>state ρ η ε g V μ s m) (Icc 0 T):=by
    have hRaw:=((coefficientCLM (weight ρ 1) m).continuous.comp_continuousOn hg)
    have hInv:ContinuousOn (fun t=>inverse ε (MaterialDiskForcingTime.forcing η V μ t) m) (Icc 0 T):=by
      by_cases hm:2≤|(m:ℝ)|
      · simpa only [inverse,if_pos hm] using (hForceAC m).1.continuousOn.div_const (frequency ε m)
      · simpa only [inverse,if_neg hm] using (continuousOn_const:ContinuousOn (fun _:ℝ=>(0:ℂ)) (Icc 0 T))
    exact hRaw.add hInv
  have hh:=WienerMovingDifferenceContinuity.continuous_norms (α:=uIcc a b) hδ
    (σ:=fun s=>σ s) (r:=fun s=>r s) (f:=fun s=>state ρ η ε g V μ s) (g:=fun _=>(0:ℤ→ℂ))
    (fun s=>(hPoint s s.property).1) (fun _=>by simp)
    (fun s=>(hPoint s s.property).2) (fun _=>by simpa only [wienerNorm,Pi.zero_apply,norm_zero,mul_zero,tsum_zero] using hMstate)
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
end EulerLean.Patch.MaterialClosedDiskForcingC1
