import EulerLean.Patch.MaterialCorrectedIntegralC1
import EulerLean.Patch.MaterialPointwiseResidualTameC1
import EulerLean.Patch.MaterialMovingStateRegularityC0
import EulerLean.Patch.MaterialInfiniteEnergy

/-!
# Genuine full corrected energy with first time regularity

Source PDF p.87. Actual graph identification first derives original
weighted first integrability. Actual C1 forcing gives coefficient AC
and true remainder row integrability before integration. Honest raw
available-strip sums/caps plus original spatial div/curl give actual
corrected sums/caps. Strict moving-strip tails then yield BOTH norm
continuities and temporal integrability, without a larger-strip path.
The actual tame residual is measurably dominated before the genuine
finite energy inequalities pass to the full Fourier sum. The same
original state/remainder, positive correction and 2/3 dissipation are
retained. No joint temporal infinity, full energy or continuation input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialAboveBaseEnergyC1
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
include hK hsPe hPe hGPe hHPe hCD hID hU hVC hV hG hDiv hCurl hR hηR hM hTube hA hMat hODE

theorem source_energy {a b ρ₀ v δ:ℝ} {σ:ℝ→ℝ}
    (hab:a≤b) (hv:0≤v) (hδ:0<δ) (hsub:uIcc a b⊆Ioo (0:ℝ) T)
    (hrange:∀t∈uIcc a b,0≤ρ₀-v*t ∧ ρ≤σ t ∧ σ t≤1/4)
    (hSum:∀t∈uIcc a b,Summable (fun m=>weight (σ t) 1 m*
      ‖coefficients (weight ρ 1) (g t) m‖))
    (hCap:∀t∈uIcc a b,wienerNorm (σ t) 1 (coefficients (weight ρ 1) (g t))≤1/1024)
    (hGap:∀t∈uIcc a b,ρ₀-v*t+δ≤σ t):
    ContinuousOn (fun t=>wienerNorm (ρ₀-v*t) 1 (state ρ η ε g V μ t)) (uIcc a b) ∧
    ContinuousOn (fun t=>wienerNorm (ρ₀-v*t) 2 (state ρ η ε g V μ t)) (uIcc a b) ∧
    IntervalIntegrable (fun t=>wienerNorm (ρ₀-v*t) 2 (state ρ η ε g V μ t)) volume a b ∧
    IntervalIntegrable (fun t=>wienerNorm (ρ₀-v*t) 1 (remainder hρ.le η ε g c V μ t)) volume a b ∧
    wienerNorm (ρ₀-v*b) 1 (state ρ η ε g V μ b)+
      ((2/3:ℝ)*v)*(∫t in a..b,wienerNorm (ρ₀-v*t) 2 (state ρ η ε g V μ t))≤
      wienerNorm (ρ₀-v*a) 1 (state ρ η ε g V μ a)+
        ∫t in a..b,wienerNorm (ρ₀-v*t) 1 (remainder hρ.le η ε g c V μ t):=by
  have hActual:=MaterialCorrectedDynamicsC1.actual_equation_and_ac hρ hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
    hK hsPe hPe hGPe hHPe hCD hID hU hVC hV hG hDiv hCurl hR hηR hM hTube hA hMat hODE
  have hRI:=MaterialCorrectedIntegralC1.source_remainder_integrable hρ hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
    hK hsPe hPe hGPe hHPe hCD hID hU hVC hV hG hDiv hCurl hR hηR hM hTube hA hMat hODE (ρ₀:=ρ₀) (v:=v) hsub
  have hMoment:=(MaterialDiskForcingTimeC1.original_centroid hρ hT.le hη hg hc hsmall hReal hHigh
    hK hsPe hPe hGPe hHPe hCD hID).1
  let B:=1/1024+16*DiskForcingCoefficients.boundConstant*A*η^2
  have hB:0≤B:=by
    have hC:=DiskForcingCoefficients.boundConstant_pos.le
    dsimp only [B];positivity
  have hPoint (s:ℝ) (hs:s∈uIcc a b):
      Summable (fun m=>weight (σ s) 1 m*‖state ρ η ε g V μ s m‖) ∧
      wienerNorm (σ s) 1 (state ρ η ε g V μ s)≤B:=by
    have ht:η^2*s∈Ioo (0:ℝ) (η^2*T):=
      ⟨mul_pos (sq_pos_of_pos hη) (hsub hs).1,
        mul_lt_mul_of_pos_left (hsub hs).2 (sq_pos_of_pos hη)⟩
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
      hR hball hBound hη hηR (hrange s hs).2.2
    have hf:Summable (fun m=>weight (σ s) 1 m*‖MaterialDiskForcingTime.forcing η V μ s m‖) ∧
        wienerNorm (σ s) 1 (MaterialDiskForcingTime.forcing η V μ s)≤
          4*DiskForcingCoefficients.boundConstant*A*η^2:=by
      rw [MaterialDiskForcingTime.forcing_eq_selected hη hMoment V (Ioo_subset_Icc_self (hsub hs))]
      exact ⟨hh.1,hh.2.1⟩
    have hi:=inverse_gain hε (MaterialDiskForcingTime.forcing η V μ s) hf.1
    have hInv:wienerNorm (σ s) 1 (inverse ε (MaterialDiskForcingTime.forcing η V μ s))≤
        4*wienerNorm (σ s) 1 (MaterialDiskForcingTime.forcing η V μ s):=by
      linarith only [hi.2.2,RegularLogRemainderDifference.wienerNorm_nonneg (σ s) 2 (inverse ε (MaterialDiskForcingTime.forcing η V μ s))]
    have hAdd:=WienerLogDifference.weighted_add (weight (σ s) 1)
      (fun m=>(weight_pos (σ s) 1 m).le) _ _ (hSum s hs) hi.1
    refine ⟨hAdd.1,hAdd.2.trans ?_⟩
    have hF:=mul_le_mul_of_nonneg_left hf.2 (by norm_num : (0:ℝ)≤4)
    change wienerNorm (σ s) 1 (coefficients (weight ρ 1) (g s))+
      wienerNorm (σ s) 1 (inverse ε (MaterialDiskForcingTime.forcing η V μ s))≤B
    dsimp only [B]
    linarith only [hCap s hs,hInv,hF]
  have hCoeff (m:ℤ):ContinuousOn (fun s=>state ρ η ε g V μ s m) (uIcc a b):=
    (hActual.2 a b hsub m).continuousOn
  have hTail:=WienerMovingDifferenceContinuity.continuous_norms (α:=uIcc a b) hδ
    (σ:=fun s=>σ s) (r:=fun s=>ρ₀-v*s)
    (f:=fun s=>state ρ η ε g V μ s) (g:=fun _=>(0:ℤ→ℂ))
    (fun s=>(hPoint s s.property).1) (fun _=>by simp)
    (fun s=>(hPoint s s.property).2)
    (fun _=>by simpa only [wienerNorm,Pi.zero_apply,norm_zero,mul_zero,tsum_zero] using hB)
    (fun m=>(hCoeff m).domRestrict) (fun _=>continuous_const) (by fun_prop) (fun s=>hGap s s.property)
  have hReg:
      ContinuousOn (fun t=>wienerNorm (ρ₀-v*t) 1 (state ρ η ε g V μ t)) (uIcc a b) ∧
      ContinuousOn (fun t=>wienerNorm (ρ₀-v*t) 2 (state ρ η ε g V μ t)) (uIcc a b):=by
    constructor
    · rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun t:uIcc a b=>wienerNorm (ρ₀-v*t) 1 (state ρ η ε g V μ t))
      simpa only [sub_zero] using hTail.2.1
    · rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun t:uIcc a b=>wienerNorm (ρ₀-v*t) 2 (state ρ η ε g V μ t))
      simpa only [sub_zero] using hTail.2.2
  have hQ1C:=hReg.1
  have hQ2C:=hReg.2
  have hDfull:IntervalIntegrable (fun t=>wienerNorm (ρ₀-v*t) 2 (state ρ η ε g V μ t)) volume a b:=hReg.2.intervalIntegrable
  have hBounds (t:ℝ) (ht:t∈uIcc a b):=
    MaterialPointwiseResidualTameC1.source_bound hρ hT.le hη hε hg hc hsmall hReal hHigh
      hK hsPe hPe hGPe hHPe hCD hID hU hV hG hDiv hCurl hA0 hM hR hηR hTube hA hMat (hrange t ht).1 (hrange t ht).2.2
      (hrange t ht).2.1 (by linarith only [hGap t ht,hδ]) (hsub ht) (hSum t ht) (hCap t ht)
  have hqMeas:AEStronglyMeasurable
      (fun t=>wienerNorm (ρ₀-v*t) 1 (remainder hρ.le η ε g c V μ t))
      ((volume:Measure ℝ).restrict (uIoc a b)):=by
    have hw (m:ℤ):Measurable (fun t:ℝ=>weight (ρ₀-v*t) 1 m):=by unfold weight;fun_prop
    exact (AEMeasurable.tsum (fun m=>(hw m).aemeasurable.mul
      (intervalIntegrable_iff.mp (hRI.1 m)).aestronglyMeasurable.aemeasurable.norm)).aestronglyMeasurable
  have hMajor:ContinuousOn
      (fun t=>WienerMaterialResidualTame.boundConstant A M*
        ((wienerNorm (ρ₀-v*t) 1 (state ρ η ε g V μ t)+η^2)*
          wienerNorm (ρ₀-v*t) 2 (state ρ η ε g V μ t)+
          η^2*(wienerNorm (ρ₀-v*t) 1 (state ρ η ε g V μ t)+η^2))) (uIcc a b):=
    (((hQ1C.add continuousOn_const).mul hQ2C).add ((hQ1C.add continuousOn_const).const_mul (η^2))).const_mul _
  have hFfull:IntervalIntegrable (fun t=>wienerNorm (ρ₀-v*t) 1 (remainder hρ.le η ε g c V μ t)) volume a b:=by
    apply hMajor.intervalIntegrable.mono_fun hqMeas
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have hn:0≤wienerNorm (ρ₀-v*t) 1 (remainder hρ.le η ε g c V μ t):=
      tsum_nonneg (fun m=>mul_nonneg (weight_pos _ _ m).le (norm_nonneg _))
    rw [Real.norm_of_nonneg hn]
    exact (hBounds t (uIoc_subset_uIcc ht)).2.2.2.trans (le_abs_self _)
  have hFD (N:ℕ):IntervalIntegrable
      (fun t=>∑m∈band N,weight (ρ₀-v*t) 2 m*‖state ρ η ε g V μ t m‖) volume a b:=by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_finsetSum
    intro m hm
    have hw:ContinuousOn (fun t=>weight (ρ₀-v*t) 2 m) (uIcc a b):=by unfold weight;fun_prop
    exact hw.mul (hActual.2 a b hsub m).continuousOn.norm
  have hIcc:Icc a b=uIcc a b:=(uIcc_of_le hab).symm
  have hLow (t:ℝ) (ht:t∈Icc a b):=MaterialInfiniteEnergy.low_modes (η:=η) (ε:=ε) hρ.le g c V μ t
    (hHigh t (Ioo_subset_Icc_self (hsub (hIcc ▸ ht))))
  refine ⟨hQ1C,hQ2C,hDfull,hFfull,?_⟩
  apply WienerInfiniteEnergy.integrated_energy_limit hab (state ρ η ε g V μ) (remainder hρ.le η ε g c V μ)
    (fun t ht=>(hBounds t (hIcc ▸ ht)).1) (fun t ht=>(hBounds t (hIcc ▸ ht)).2.1)
    (fun t ht=>(hBounds t (hIcc ▸ ht)).2.2.1)
    (fun t ht m hm=>(hLow t ht m hm).1) (fun t ht m hm=>(hLow t ht m hm).2)
    hFD (fun N=>hRI.2 (band N)) hDfull hFfull
  intro N
  exact MaterialCorrectedIntegralC1.source_integrated_dissipation hρ hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
    hK hsPe hPe hGPe hHPe hCD hID hU hVC hV hG hDiv hCurl hR hηR hM hTube hA hMat hODE
    (band N) (fun m hm=>((mem_band_iff N m).mp hm).1) hab hv hsub

end Source
end EulerLean.Patch.MaterialAboveBaseEnergyC1
