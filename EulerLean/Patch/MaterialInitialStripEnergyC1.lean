import EulerLean.Patch.MaterialInitialStripBootstrapC1
import EulerLean.Foundation.InteriorDissipationIntegrability

/-!
# Actual full initial-strip dissipation with first time regularity

Source PDF p.87. The actual C1 bootstrap first proves strict corrected
smallness and closed norm continuity without an initial analytic gap.
Genuine compact-interior energy and tame residual integrability then
supply absorbed estimates. Only afterward does the proved improper
integral criterion establish full temporal dissipation integrability,
before actual energy extends to both original closed endpoints.
The literal state/remainder, original age, physical eta² horizon and
Lambda/3 dissipation are unchanged. Raw growth, initial budget and
horizon remain honest inputs; no full energy, corrected-state bound,
time infinity or continuation certificate is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialInitialStripEnergyC1
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier WienerProjections
open MaterialCorrectedDynamics WienerFiniteHighBand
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
variable {Pe:ℝ×Plane→ℝ} {K:Set Plane} (hKc:IsCompact K)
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
variable {R A M:ℝ} (hA0:0≤A) (hR:0<R) (hηR:η≤R/4) (hM:0≤M)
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
include hA0 hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
include hKc hsPe hPe hGPe hHPe hCD hID hU hVC hV hG hDiv hCurl hR hηR hM hTube hA hMat hODE

theorem source_energy {κ vloc B J K Λ:ℝ} (hκ:κ≤1/4) (hvloc:0≤vloc)
    (hSpeed:vloc<Λ*η^2) (hJ:0≤J)
    (hRawSum:∀s∈Icc (0:ℝ) T,Summable (fun m=>weight (κ-vloc*s) 1 m*
      ‖coefficients (weight ρ 1) (g s) m‖))
    (hRawCap:∀s∈Icc (0:ℝ) T,wienerNorm (κ-vloc*s) 1
      (coefficients (weight ρ 1) (g s))≤1/1024)
    (hGrowth:∀s∈Icc (0:ℝ) T,wienerNorm (κ-vloc*s) 1 (coefficients (weight ρ 1) (g s))≤
      wienerNorm κ 1 (coefficients (weight ρ 1) (g 0))+B*s)
    (hInitial:wienerNorm κ 1 (coefficients (weight ρ 1) (g 0))≤J*η^2)
    (hK:J+16*DiskForcingCoefficients.boundConstant*A<K)
    (hΛ:3*WienerMaterialResidualTame.boundConstant A M*(K+1)≤Λ)
    (hrange:∀s∈Icc (0:ℝ) T,0≤κ-(Λ*η^2)*s ∧ρ≤κ-vloc*s)
    (hHorizon:WienerMaterialResidualTame.boundConstant A M*(K+1)*(η^2*T)<
      K-(J+16*DiskForcingCoefficients.boundConstant*A)):
    IntervalIntegrable (fun s=>wienerNorm (κ-(Λ*η^2)*s) 2 (state ρ η ε g V μ s)) volume 0 T ∧
    (∀s∈Icc (0:ℝ) T,wienerNorm (κ-(Λ*η^2)*s) 1 (state ρ η ε g V μ s)<K*η^2) ∧
    ∀a∈Icc (0:ℝ) T,∀b∈Icc a T,
      wienerNorm (κ-(Λ*η^2)*b) 1 (state ρ η ε g V μ b)+
        (Λ/3)*η^2*(∫s in a..b,wienerNorm (κ-(Λ*η^2)*s) 2 (state ρ η ε g V μ s))≤
      wienerNorm (κ-(Λ*η^2)*a) 1 (state ρ η ε g V μ a)+
        WienerMaterialResidualTame.boundConstant A M*(K+1)*η^4*(b-a) ∧
      wienerNorm (κ-(Λ*η^2)*b) 1 (state ρ η ε g V μ b)≤
      wienerNorm (κ-(Λ*η^2)*a) 1 (state ρ η ε g V μ a)+
        WienerMaterialResidualTame.boundConstant A M*(K+1)*η^4*(b-a):=by
  have hBoot:=MaterialInitialStripBootstrapC1.source_bootstrap hρ hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
    hKc hsPe hPe hGPe hHPe hCD hID hU hVC hV hG hDiv hCurl hA0 hR hηR hM hTube hA hMat hODE
    hκ hvloc hSpeed hJ hRawSum hRawCap hGrowth hInitial hK hΛ hrange hHorizon
  let w:=Λ*η^2
  let Q:ℝ→ℝ:=fun s=>wienerNorm (κ-w*s) 1 (state ρ η ε g V μ s)
  let D:ℝ→ℝ:=fun s=>wienerNorm (κ-w*s) 2 (state ρ η ε g V μ s)
  let q:ℝ→ℝ:=fun s=>wienerNorm (κ-w*s) 1 (remainder hρ.le η ε g c V μ s)
  have hw:0≤w:=hvloc.trans hSpeed.le
  have hdiff:0<w-vloc:=sub_pos.mpr hSpeed
  have hσ (s:ℝ) (hs:s∈Icc (0:ℝ) T):κ-vloc*s≤1/4:=by
    linarith only [mul_nonneg hvloc hs.1,hκ]
  have hEnergy (a:ℝ) (ha:a∈Ioo (0:ℝ) T) (b:ℝ) (hb:b∈Ioo (0:ℝ) T) (hab:a≤b):=
    MaterialAboveBaseEnergyC1.source_energy hρ hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
      hKc hsPe hPe hGPe hHPe hCD hID hU hVC hV hG hDiv hCurl hA0 hR hηR hM hTube hA hMat hODE
      (ρ₀:=κ) (v:=w) (σ:=fun s=>κ-vloc*s) hab hw (mul_pos hdiff ha.1)
      (by rw [uIcc_of_le hab];exact fun s hs=>⟨ha.1.trans_le hs.1,hs.2.trans_lt hb.2⟩)
      (fun s hs=>by
        have hst:s∈Icc (0:ℝ) T:=by
          have hh:s∈Icc a b:=uIcc_of_le hab ▸ hs
          exact ⟨ha.1.le.trans hh.1,hh.2.trans hb.2.le⟩
        exact ⟨(hrange s hst).1,(hrange s hst).2,hσ s hst⟩)
      (fun s hs=>hRawSum s (by
        have hh:s∈Icc a b:=uIcc_of_le hab ▸ hs
        exact ⟨ha.1.le.trans hh.1,hh.2.trans hb.2.le⟩))
      (fun s hs=>hRawCap s (by
        have hh:s∈Icc a b:=uIcc_of_le hab ▸ hs
        exact ⟨ha.1.le.trans hh.1,hh.2.trans hb.2.le⟩))
      (fun s hs=>by
        have has:a≤s:=(uIcc_of_le hab ▸ hs).1
        nlinarith only [mul_nonneg hdiff.le (sub_nonneg.mpr has)])
  have hRate:∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 T)),
      q s≤WienerMaterialResidualTame.boundConstant A M*((Q s+η^2)*D s+η^2*(Q s+η^2)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hst:=Ioo_subset_Icc_self hs
    exact (MaterialPointwiseResidualTameC1.source_bound hρ hT.le hη hε hg hc hsmall hReal hHigh
      hKc hsPe hPe hGPe hHPe hCD hID hU hV hG hDiv hCurl hA0 hM hR hηR hTube hA hMat
      (hrange s hst).1 (hσ s hst) (hrange s hst).2
      (by nlinarith only [mul_pos hdiff hs.1]) hs (hRawSum s hst) (hRawCap s hst)).2.2.2
  have hC0:0≤WienerMaterialResidualTame.boundConstant A M:=
    zero_le_one.trans (WienerMaterialResidualTame.one_le_boundConstant hA0 hM)
  have hCd:=DiskForcingCoefficients.boundConstant_pos.le
  have hK0:0≤J+16*DiskForcingCoefficients.boundConstant*A:=by positivity
  have hKn:0≤K:=hK0.trans hK.le
  have hDp (s:ℝ):0≤D s:=tsum_nonneg (fun m=>mul_nonneg (weight_pos _ _ m).le (norm_nonneg _))
  have hQp (s:ℝ):0≤Q s:=tsum_nonneg (fun m=>mul_nonneg (weight_pos _ _ m).le (norm_nonneg _))
  have hDae:∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 T)),0≤D s:=Eventually.of_forall hDp
  have hAbs (a:ℝ) (ha:a∈Ioo (0:ℝ) T) (b:ℝ) (hb:b∈Ioo (0:ℝ) T) (hab:a≤b):
      Q b+(Λ/3)*η^2*(∫s in a..b,D s)≤Q a+
        WienerMaterialResidualTame.boundConstant A M*(K+1)*η^4*(b-a):=by
    have hsub:Icc a b⊆Ioo (0:ℝ) T:=fun s hs=>⟨ha.1.trans_le hs.1,hs.2.trans_lt hb.2⟩
    have hm:(volume:Measure ℝ).restrict (Icc a b)≤volume.restrict (Ioo 0 T):=
      Measure.restrict_mono hsub le_rfl
    exact (IntegratedNonlinearAbsorption.stopped_bound hab hC0 hKn hΛ
      (hEnergy a ha b hb hab).2.2.1 (hEnergy a ha b hb hab).2.2.2.1
      (hDae.filter_mono (ae_mono hm)) (hRate.filter_mono (ae_mono hm))
      (fun s hs=>(hBoot.2.2 s (Ioo_subset_Icc_self (hsub hs))).le)
      (hEnergy a ha b hb hab).2.2.2.2).1
  have hd:0<(Λ/3)*η^2:=by
    have hwp:0<Λ*η^2:=hvloc.trans_lt hSpeed
    nlinarith only [hwp]
  have hL:0≤WienerMaterialResidualTame.boundConstant A M*(K+1)*η^4:=by positivity
  have hClosed:=InteriorDissipationIntegrability.closed_energy hT.le hd hL
    (fun a ha b hb hab=>(hEnergy a ha b hb hab).2.2.1) hDae
    (fun s _=>hQp s) (fun s hs=>(hBoot.2.2 s (Ioo_subset_Icc_self hs)).le) hAbs hBoot.2.1
  refine ⟨hClosed.1,hBoot.2.2,?_⟩
  intro a ha b hb
  have hInt:0≤∫s in a..b,D s:=intervalIntegral.integral_nonneg_of_ae_restrict hb.1 (Eventually.of_forall hDp)
  have hRest:0≤(Λ/3)*η^2*(∫s in a..b,D s):=mul_nonneg hd.le hInt
  exact ⟨hClosed.2 a ha b hb,by linarith only [hClosed.2 a ha b hb,hRest]⟩

end Source
end EulerLean.Patch.MaterialInitialStripEnergyC1
