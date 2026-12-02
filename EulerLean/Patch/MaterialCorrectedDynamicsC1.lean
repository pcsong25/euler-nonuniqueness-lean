import EulerLean.Patch.MaterialCorrectedDynamics
import EulerLean.Patch.MaterialDiskForcingTimeC1

/-!
# Literal original corrected dynamics from C0/C1 exterior data

Source PDF pp.86--87. Reuse the LITERAL existing corrected state and
remainder, with the positive inverse-forcing correction and original
imaginary phase. The actual original graph identification gives weighted
first integrability before centroid identity/C1. Actual first-time field
and spatial-Jacobian regularity give genuine forcing jets and AC before
corrected dynamics and finite energy differentiation.

The coefficient ODE and graph data are actual preceding construction
outputs. No forcing derivative, corrected AC, assigned energy inequality,
joint time infinity or continuation certificate is incoming. Only true
interior jets are used; the original eta-squared clock is retained.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialCorrectedDynamicsC1
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier MaterialCorrectedDynamics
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
variable (hODE:∀s∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun t=>coefficients (weight ρ 1) (g t) m)
  (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (g s)) m+
    ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (g s) m+
    WienerSourceNormalRate.forcing hρ.le η (V (η^2*s)) (c s) (g s) m else 0) s)
include hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
include hK hsPe hPe hGPe hHPe hCD hID hU hVC hV hG hDiv hCurl hR hηR hM hTube hA hMat hODE

theorem actual_equation_and_ac:
    (∀s∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun t=>state ρ η ε g V μ t m)
      (diagonal ε (state ρ η ε g V μ s) m+remainder hρ.le η ε g c V μ s m) s) ∧
    ∀a b:ℝ,uIcc a b⊆Ioo (0:ℝ) T→∀m:ℤ,
      AbsolutelyContinuousOnInterval (fun t=>state ρ η ε g V μ t m) a b := by
  have hMoment:=(MaterialDiskForcingTimeC1.original_centroid hρ hT.le hη hg hc hsmall hReal hHigh
    hK hsPe hPe hGPe hHPe hCD hID).1
  have hJets:=MaterialDiskForcingTimeC1.source_derivative_bound hρ hT.le hη hg hc hsmall hReal hHigh
    hK hsPe hPe hGPe hHPe hCD hID hU hV hG hDiv hCurl hR hηR hρmax hTube hA (fun _=>M) hMat
  have hForceAC:=MaterialDiskForcingTimeC1.forcing_coefficient_ac hρ hT.le hη hg hc hsmall hReal hHigh
    hK hsPe hPe hGPe hHPe hCD hID hT hU hVC hV hG hDiv hCurl hR hηR hρmax hM hTube hA hMat
  have hForceC (m:ℤ):ContinuousOn (fun s=>MaterialDiskForcingTime.forcing η V μ s m) (Icc 0 T):=
    (hForceAC m).1.continuousOn
  refine ⟨?_,?_⟩
  · intro s hs m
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
    have hD:=WienerActualForcingCorrection.corrected_equation hρ.le hρmax hε
      ((hsmall s (Ioo_subset_Icc_self hs)).trans (by norm_num)) (hHigh s (Ioo_subset_Icc_self hs))
      (hReal s (Ioo_subset_Icc_self hs)) (hg2 s (Ioo_subset_Icc_self hs)) hS (hVs.differentiableOn (by simp))
      (fun x hx=>hDiv (η^2*s,x) hx) (fun x hx=>hCurl (η^2*s,x) hx)
      hR hball hBound hη hηR ⟨hMom.1,hb⟩ (hODE s hs) (hJets s hs).1 m
    simpa only [state,remainder,Pi.add_apply,add_assoc] using hD
  · intro a b hsub m
    have hM0:0≤(4*DiskForcingCoefficients.boundConstant)*η^4*M:=by
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) DiskForcingCoefficients.boundConstant_pos.le)
        (by positivity)) hM
    exact MaterialForcingAC.corrected_coefficient_ac hT hM0 hgD hForceC hJets hsub m
theorem ae_finite_energy_rate (s:Finset ℤ) (hhigh:∀m∈s,2≤|(m:ℝ)|)
    {a b ρ₀ v:ℝ} (hab:a≤b) (hv:0≤v) (hsub:uIcc a b⊆Ioo (0:ℝ) T):
    ∀ᵐt∂((volume:Measure ℝ).restrict (Ioo a b)),
      deriv (fun u=>WienerMovingRadiusRate.energy s (ρ₀-v*u) (state ρ η ε g V μ u)) t≤
        -(2/3:ℝ)*v*(∑m∈s,weight (ρ₀-v*t) 2 m*‖state ρ η ε g V μ t m‖)+
          WienerMovingRadiusRate.energy s (ρ₀-v*t) (remainder hρ.le η ε g c V μ t) := by
  have hActual:=actual_equation_and_ac hρ hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
    hK hsPe hPe hGPe hHPe hCD hID hU hVC hV hG hDiv hCurl hR hηR hM hTube hA hMat hODE
  apply WienerMovingRadiusAC.ae_energy_deriv_le s hhigh hab hv (fun m _=>hActual.2 a b hsub m)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  intro m hm
  have htT:t∈Ioo (0:ℝ) T:=hsub (by simpa only [uIcc_of_le hab] using Ioo_subset_Icc_self ht)
  have hD:=hActual.1 t htT m
  have hFreq:frequency ε m=Complex.I*((-ε*((m:ℝ)-(m.sign:ℝ)):ℝ):ℂ):=by
    simp only [frequency,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_sub]
    ring
  simpa only [CircularMultiplier.diagonal,hFreq] using hD

end Source
end EulerLean.Patch.MaterialCorrectedDynamicsC1
