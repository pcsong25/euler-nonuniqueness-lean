import EulerLean.Patch.MaterialPointwiseResidualTame
import EulerLean.Patch.MaterialDiskForcingTimeC1

/-!
# Actual above-base tame corrected residual with first time regularity

Source PDF p.87. Genuine larger-strip summability constructs the ACTUAL
real/high state. Exact coefficient/radius compatibility identifies its
chart and the original material residual before comparing their norms.
A strict gap gives order-two summability; no larger-strip time path or
reverse restriction is supplied. Original weighted first integrability
and centroid identity precede actual C1 material forcing jets/SUM.

The LITERAL original state/remainder and SAME C(A,M) are retained at every
target radius, with signed inverse-force cancellation. Ordinary original
field/spatial-Jacobian C1 and compact scalar spatial C0 data suffice;
no temporal infinity, desired residual/SUM, energy or continuation oracle.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialPointwiseResidualTameC1
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier WienerRadiusRestriction
open MaterialCorrectedDynamics
open scoped Topology
local notation "E"=>Space ℤ

section Source
variable {ρ η T:ℝ} (hρ:0<ρ) (hT:0≤T) (hη:0<η) {ε:ℝ} (hε:ε^2=1)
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
variable {U:Set (ℝ×Plane)} (hU:IsOpen U)
variable (hV:ContDiffOn ℝ 1 (Function.uncurry V) U)
variable (hG:ContDiffOn ℝ 1 (MaterialStreamHessian.spatialJacobian (Function.uncurry V)) U)
variable (hDiv:∀p∈U,PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
variable (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
variable {R A M:ℝ} (hA0:0≤A) (hM0:0≤M) (hR:0<R) (hηR:η≤R/4)
variable (hTube:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.closedBall (0:Plane) R,
  (τ,MaterialDiskForcingTime.firstMoment μ τ+z)∈U)
variable (hA:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖fderiv ℝ (V τ) (MaterialDiskForcingTime.firstMoment μ τ+z)‖≤A)
variable (hMat:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖MaterialStreamHessian.materialJacobian (Function.uncurry V) (deriv (MaterialDiskForcingTime.firstMoment μ) τ)
    (τ,MaterialDiskForcingTime.firstMoment μ τ+z)‖≤M)
include hρ hT hη hε hg hc hsmall hReal hHigh hK hsPe hPe hGPe hHPe hCD hID
include hM0 hU hV hG hDiv hCurl hR hηR hA0 hTube hA hMat

theorem source_bound {β σ:ℝ} (hβ:0≤β) (hσmax:σ≤1/4) (hρσ:ρ≤σ) (hβσ:β<σ)
    {s:ℝ} (hs:s∈Ioo (0:ℝ) T)
    (hSum:Summable (fun m=>weight σ 1 m*‖coefficients (weight ρ 1) (g s) m‖))
    (hCap:wienerNorm σ 1 (coefficients (weight ρ 1) (g s))≤1/1024):
    Summable (fun m=>weight β 1 m*‖state ρ η ε g V μ s m‖) ∧
    Summable (fun m=>weight β 2 m*‖state ρ η ε g V μ s m‖) ∧
    Summable (fun m=>weight β 1 m*‖remainder hρ.le η ε g c V μ s m‖) ∧
    wienerNorm β 1 (remainder hρ.le η ε g c V μ s)≤WienerMaterialResidualTame.boundConstant A M*
      ((wienerNorm β 1 (state ρ η ε g V μ s)+η^2)*wienerNorm β 2 (state ρ η ε g V μ s)+
        η^2*(wienerNorm β 1 (state ρ η ε g V μ s)+η^2)):=by
  have hσ:0≤σ:=hρ.le.trans hρσ
  have hβq:β≤1/4:=hβσ.le.trans hσmax
  obtain ⟨G,hCoeff,hDown,hNorm,hRealG,hHighG,_⟩:=WienerAvailableRadiusState.exists_state hρ.le hρσ
    (g s) (hReal s (Ioo_subset_Icc_self hs)) (hHigh s (Ioo_subset_Icc_self hs)) hSum hCap (by norm_num)
  have hG64:‖G‖≤1/64:=hNorm.trans (by norm_num)
  let Gb:E:=radiusOperator hβσ.le 1 G
  have hGb64:‖Gb‖≤1/64:=(WienerChartRadiusCompatibility.norm_radius_le hβσ.le G).trans hG64
  have hGbReal:=WienerChartRadiusCompatibility.preserves_reality hβσ.le G hRealG
  have hGbHigh:=WienerChartRadiusCompatibility.preserves_high hβσ.le G hHighG
  have hPhys:coefficients (weight β 1) Gb=coefficients (weight ρ 1) (g s):=by
    rw [show coefficients (weight β 1) Gb=coefficients (weight σ 1) G from
      physical_coefficients_radiusOperator hβσ.le 1 G,hCoeff]
  have hGain:=WienerDerivativeGain.weighted_bound hβσ 1 hSum
  have hGb2:Summable (fun m=>weight β 2 m*‖coefficients (weight β 1) Gb m‖):=by
    rw [hPhys];exact hGain.1
  have hMoment:=(MaterialDiskForcingTimeC1.original_centroid hρ hT hη hg hc hsmall hReal hHigh
    hK hsPe hPe hGPe hHPe hCD hID).1
  have hJets:=MaterialDiskForcingTimeC1.source_derivative_bound hρ hT hη hg hc hsmall hReal hHigh
    hK hsPe hPe hGPe hHPe hCD hID hU hV hG hDiv hCurl hR hηR hβq hTube hA (fun _=>M) hMat
  have ht:η^2*s∈Ioo (0:ℝ) (η^2*T):=
    ⟨mul_pos (sq_pos_of_pos hη) hs.1,mul_lt_mul_of_pos_left hs.2 (sq_pos_of_pos hη)⟩
  have hMom:=hMoment (η^2*s) (Ioo_subset_Icc_self ht)
  have hb:MaterialDiskForcingTime.firstMoment μ (η^2*s)=c s:=by
    simpa only [mul_div_cancel_left₀ s (pow_ne_zero 2 hη.ne')] using hMom.2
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
  have hVsD:=hVs.differentiableOn (by simp)
  have hQ:=WienerActualResidualBounds.actual_state_bounds hβq Gb hGb2
    hS hVsD (fun x hx=>hDiv (η^2*s,x) hx) (fun x hx=>hCurl (η^2*s,x) hx) hR hball hBound hη hηR hε
  dsimp only at hQ
  have hq:=WienerActualResidualBounds.corrected_bound_in_state hβ hβq Gb hGb64 hGbHigh hGbReal hGb2
    hS hVsD (fun x hx=>hDiv (η^2*s,x) hx) (fun x hx=>hCurl (η^2*s,x) hx) hR hball hBound hη hηR hε
    (hJets s hs).2.1
  dsimp only at hq
  have hf:MaterialDiskForcingTime.forcing η V μ s=WienerActualForcingCorrection.disk η (V (η^2*s)) (c s):=
    MaterialDiskForcingTime.forcing_eq_selected hη hMoment V (Ioo_subset_Icc_self hs)
  have hz:CircularForcingCorrection.state ε (coefficients (weight β 1) Gb)
      (WienerActualForcingCorrection.disk η (V (η^2*s)) (c s))=state ρ η ε g V μ s:=by
    rw [hPhys,←hf];rfl
  have hbase:WienerActualForcingCorrection.residual hρ.le η ε (V (η^2*s)) (c s) (g s)=
      WienerActualForcingCorrection.residual hσ η ε (V (η^2*s)) (c s) G:=by
    rw [←hDown]
    exact WienerCorrectedRadiusCompatibility.residual hρ.le hσ hρσ η ε (V (η^2*s)) (c s) G hG64
  have hbeta:WienerActualForcingCorrection.residual hβ η ε (V (η^2*s)) (c s) Gb=
      WienerActualForcingCorrection.residual hσ η ε (V (η^2*s)) (c s) G:=
    WienerCorrectedRadiusCompatibility.residual hβ hσ hβσ.le η ε (V (η^2*s)) (c s) G hG64
  have hqe:WienerActualForcingCorrection.residual hβ η ε (V (η^2*s)) (c s) Gb+
      inverse ε (fun m=>deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s)=remainder hρ.le η ε g c V μ s:=by
    rw [hbeta,←hbase];rfl
  rw [hz] at hQ hq
  rw [hqe] at hq
  have hd:=mul_le_mul_of_nonneg_left (hJets s hs).2.2 (by norm_num : (0:ℝ)≤4)
  refine ⟨hQ.1,hQ.2.1,hq.1,hq.2.trans ?_⟩
  have hRaw:2048*|ε| *RadialNormalRemainder.phase β^2*
      (wienerNorm β 1 (state ρ η ε g V μ s)+16*DiskForcingCoefficients.boundConstant*A*η^2)*
      (wienerNorm β 2 (state ρ η ε g V μ s)+16*DiskForcingCoefficients.boundConstant*A*η^2)+
      (4*RadialExteriorSeriesChange.boundConstant)*A*η^2*
      (wienerNorm β 2 (state ρ η ε g V μ s)+16*DiskForcingCoefficients.boundConstant*A*η^2)+
      4*wienerNorm β 1 (fun m=>deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s)≤
      2048*|ε| *RadialNormalRemainder.phase β^2*
      (wienerNorm β 1 (state ρ η ε g V μ s)+16*DiskForcingCoefficients.boundConstant*A*η^2)*
      (wienerNorm β 2 (state ρ η ε g V μ s)+16*DiskForcingCoefficients.boundConstant*A*η^2)+
      (4*RadialExteriorSeriesChange.boundConstant)*A*η^2*
      (wienerNorm β 2 (state ρ η ε g V μ s)+16*DiskForcingCoefficients.boundConstant*A*η^2)+
      16*DiskForcingCoefficients.boundConstant*η^4*M:=by linarith only [hd]
  exact hRaw.trans (WienerMaterialResidualTame.collect hβq hε hA0 hM0
    (RegularLogRemainderDifference.wienerNorm_nonneg β 1 _) (RegularLogRemainderDifference.wienerNorm_nonneg β 2 _))

end Source
end EulerLean.Patch.MaterialPointwiseResidualTameC1
