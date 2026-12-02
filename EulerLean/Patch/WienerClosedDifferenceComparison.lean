/-
Actual closed-time original-variable comparison, source PDF87--88.
The SAME two coefficient paths give actual interior finite-to-full energy.
Closed coefficient continuity and strict analytic gaps derive the moving
norm continuity and true order2 time integrability at BOTH endpoints.
Interior row continuity plus a genuine source field-difference majorant
derive forcing-norm integrability before actual endpoint passage.
The high-mode dissipation then absorbs the order2 loss. Primary continuous
integral Gronwall proves the actual original-g difference estimate with
instantaneous DeltaA alone, never its time derivative.

The absolute larger-strip order1 caps and actual source ODEs are honest
prior outputs to be supplied by the material construction/bootstrap.
No lifetime, higher-norm smallness, energy, norm continuity, forcing-I or
proportional-comparison conclusion is assumed. No new curve is selected.
-/
import EulerLean.Patch.WienerOriginalDifferenceEnergy
import EulerLean.Foundation.EndpointIntegratedEnergy
import EulerLean.Foundation.ContinuousIntegratedGronwall

noncomputable section
namespace EulerLean.Patch.WienerClosedDifferenceComparison
open Set Filter MeasureTheory Metric Euler WeightedWienerSpace CircularMultiplier
open WienerOriginalDifferenceDynamics WienerRadiusRestriction
open scoped Topology
local notation "E"=>Space ℤ

section Source
variable {ρ η ε T R:ℝ} (hρ:0≤ρ) (hρmax:ρ≤1/4) (hη:0<η) (hR:0<R) (hηR:η≤R/4)
variable {g h:ℝ→E} {b c:ℝ→Plane} {V W:ℝ→Plane→Plane} {S U:ℝ→Set Plane} {A B:ℝ→ℝ}
variable (hg:ContDiffOn ℝ 1 g (Ioo 0 T)) (hh:ContDiffOn ℝ 1 h (Ioo 0 T))
variable (hgs:∀t∈Icc (0:ℝ) T,‖g t‖≤1/64) (hhs:∀t∈Icc (0:ℝ) T,‖h t‖≤1/64)
variable (hgl:∀t∈Ioo (0:ℝ) T,WienerProjections.low (g t)=0)
variable (hhl:∀t∈Ioo (0:ℝ) T,WienerProjections.low (h t)=0)
variable (hgr:∀t∈Ioo (0:ℝ) T,WienerReality.reality (g t)=g t)
variable (hhr:∀t∈Ioo (0:ℝ) T,WienerReality.reality (h t)=h t)
variable (hg2:∀t∈Ioo (0:ℝ) T,Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (g t) m‖))
variable (hh2:∀t∈Ioo (0:ℝ) T,Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (h t) m‖))
variable (hS:∀t∈Ioo (0:ℝ) T,IsOpen (S t)) (hU:∀t∈Ioo (0:ℝ) T,IsOpen (U t))
variable (hV:∀t∈Ioo (0:ℝ) T,DifferentiableOn ℝ (V t) (S t))
variable (hW:∀t∈Ioo (0:ℝ) T,DifferentiableOn ℝ (W t) (U t))
variable (hdivV:∀t∈Ioo (0:ℝ) T,∀x∈S t,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
variable (hcurlV:∀t∈Ioo (0:ℝ) T,∀x∈S t,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
variable (hdivW:∀t∈Ioo (0:ℝ) T,∀x∈U t,PlanarDivCurl.divergenceMap (fderiv ℝ (W t) x)=0)
variable (hcurlW:∀t∈Ioo (0:ℝ) T,∀x∈U t,PlanarConvection.curlMap (fderiv ℝ (W t) x)=0)
variable (hballV:∀t∈Ioo (0:ℝ) T,closedBall (b t) R⊆S t)
variable (hballW:∀t∈Ioo (0:ℝ) T,closedBall (c t) R⊆U t)
variable (hA:∀t∈Ioo (0:ℝ) T,∀x∈sphere (b t) R,‖fderiv ℝ (V t) x‖≤A t)
variable (hB:∀t∈Ioo (0:ℝ) T,∀x∈sphere (c t) R,‖fderiv ℝ (W t) x‖≤B t)
variable (hODEg:∀t∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun s=>coefficients (weight ρ 1) (g s) m)
  (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (g t)) m+
    ChartAreaNormalRemainder.reducedCoefficients hρ ε (g t) m+
    WienerSourceNormalRate.forcing hρ η (V t) (b t) (g t) m else 0) t)
variable (hODEh:∀t∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun s=>coefficients (weight ρ 1) (h s) m)
  (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (h t)) m+
    ChartAreaNormalRemainder.reducedCoefficients hρ ε (h t) m+
    WienerSourceNormalRate.forcing hρ η (W t) (c t) (h t) m else 0) t)
include hρmax hη hR hηR hg hh hgs hhs hgl hhl hgr hhr hg2 hh2 hS hU hV hW hdivV hcurlV hdivW hcurlW
include hballV hballW hA hB hODEg hODEh

theorem source_comparison (hT:0≤T) (hgC:ContinuousOn g (Icc 0 T)) (hhC:ContinuousOn h (Icc 0 T))
    {A₀ J δ ρ₀ v:ℝ} (hA0:0≤A₀) (hJ0:0≤J) (hδ:0<δ) (hε:ε^2=1) (hη1:η≤1) (hv:0≤v)
    (hAcurrent:∀t∈Ioo (0:ℝ) T,A t≤A₀) {Δ:ℝ→ℝ}
    (hDelta:∀t∈Ioo (0:ℝ) T,∀z∈sphere (0:Plane) R,
      ‖fderiv ℝ (V t) (b t+z)-fderiv ℝ (W t) (c t+z)‖≤Δ t)
    (hDeltaI:IntervalIntegrable Δ volume 0 T)
    (hrange:∀t∈Icc (0:ℝ) T,0≤ρ₀-v*t-δ ∧ ρ₀-v*t≤ρ)
    (hG:∀t∈Icc (0:ℝ) T,wienerNorm (ρ₀-v*t) 1 (coefficients (weight ρ 1) (g t))≤J*η^2)
    (hH:∀t∈Icc (0:ℝ) T,wienerNorm (ρ₀-v*t) 1 (coefficients (weight ρ 1) (h t))≤J*η^2)
    (hAbs:WienerDifferenceRadiusBounds.boundConstant A₀ J δ*η^2≤(2/3:ℝ)*v):
    let z:=fun t=>coefficients (weight ρ 1) (g t-h t)
    let β:=fun t=>ρ₀-v*t-δ
    let C:=WienerDifferenceRadiusBounds.boundConstant A₀ J δ
    ContinuousOn (fun t=>wienerNorm (β t) 1 (z t)) (Icc 0 T) ∧
      IntervalIntegrable (fun t=>wienerNorm (β t) 2 (z t)) volume 0 T ∧
      IntervalIntegrable (fun t=>wienerNorm (β t) 1 (remainder hρ η ε g h b c V W t)) volume 0 T ∧
      (∀a∈Icc (0:ℝ) T,∀d∈Icc a T,
        wienerNorm (β d) 1 (z d)≤wienerNorm (β a) 1 (z a)+
          C*η^2*(∫t in a..d,wienerNorm (β t) 1 (z t)+Δ t)) ∧
      ∀t∈Icc (0:ℝ) T,wienerNorm (β t) 1 (z t)≤
        (wienerNorm (β 0) 1 (z 0)+C*η^2*(∫s in 0..t,Δ s))*Real.exp (C*η^2*t):=by
  dsimp only
  let z:ℝ→ℤ→ℂ:=fun t=>coefficients (weight ρ 1) (g t-h t)
  let q:ℝ→ℤ→ℂ:=remainder hρ η ε g h b c V W
  let β:ℝ→ℝ:=fun t=>ρ₀-v*t-δ
  let γ:ℝ:=ρ-δ/2
  let C:ℝ:=WienerDifferenceRadiusBounds.boundConstant A₀ J δ
  have hC:0≤C:=zero_le_one.trans (WienerDifferenceRadiusBounds.one_le_boundConstant hA0 hJ0 hδ)
  have hCe:0≤C*η^2:=mul_nonneg hC (sq_nonneg η)
  have hγ:γ<ρ:=by dsimp only [γ];linarith only [hδ]
  have hβγ:∀t∈Icc (0:ℝ) T,β t≤γ:=by
    intro t ht
    dsimp only [β,γ]
    linarith only [(hrange t ht).2,hδ]
  have hMid:(γ+ρ)/2<ρ:=by linarith only [hγ]
  have hγMid:γ<(γ+ρ)/2:=by linarith only [hγ]
  have hzC (m:ℤ):ContinuousOn (fun t=>z t m) (Icc 0 T):=
    ((coefficientCLM (weight ρ 1) m).restrictScalars ℝ).continuous.comp_continuousOn (hgC.sub hhC)
  have hzSmall (t:ℝ) (ht:t∈Icc (0:ℝ) T):‖g t-h t‖≤1/32:=by
    have hh:=norm_sub_le (g t) (h t)
    linarith only [hh,hgs t ht,hhs t ht]
  have hSumρ (t:ℝ) (ht:t∈Icc (0:ℝ) T):Summable (fun m=>weight ρ 1 m*‖z t m‖):=
    summable_coefficients (weight_pos ρ 1) (g t-h t)
  have hNρ (t:ℝ) (ht:t∈Icc (0:ℝ) T):wienerNorm ρ 1 (z t)≤1/32:=by
    rw [←norm_eq_wienerNorm]
    exact hzSmall t ht
  have hD1:=MovingWienerNormContinuity.continuousOn_norm hγ 1 hSumρ hNρ hzC
    (by dsimp only [β];fun_prop) hβγ
  have hSumMid (t:ℝ) (ht:t∈Icc (0:ℝ) T):Summable (fun m=>weight ((γ+ρ)/2) 2 m*‖z t m‖):=
    (WienerDerivativeGain.output_weighted_summability hMid 1 (g t-h t)).1
  have hNMid (t:ℝ) (ht:t∈Icc (0:ℝ) T):wienerNorm ((γ+ρ)/2) 2 (z t)≤
      WienerDerivativeGain.gainConstant ((γ+ρ)/2) ρ*(1/32):=
    (WienerDerivativeGain.output_weighted_summability hMid 1 (g t-h t)).2.trans
      (mul_le_mul_of_nonneg_left (hzSmall t ht) (WienerDerivativeGain.gainConstant_pos hMid).le)
  have hD2:=MovingWienerNormContinuity.continuousOn_norm hγMid 2 hSumMid hNMid hzC
    (by dsimp only [β];fun_prop) hβγ
  have hD1I:IntervalIntegrable (fun t=>wienerNorm (β t) 1 (z t)) volume 0 T:=hD1.2.intervalIntegrable_of_Icc hT
  have hD2I:IntervalIntegrable (fun t=>wienerNorm (β t) 2 (z t)) volume 0 T:=hD2.2.intervalIntegrable_of_Icc hT
  have hgsI:∀t∈Ioo (0:ℝ) T,‖g t‖≤1/64:=fun t ht=>hgs t (Ioo_subset_Icc_self ht)
  have hhsI:∀t∈Ioo (0:ℝ) T,‖h t‖≤1/64:=fun t ht=>hhs t (Ioo_subset_Icc_self ht)
  have hInterior:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),t∈Ioo (0:ℝ) T:=by
    rw [←Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ:=(volume:Measure ℝ)) (a:=0) (b:=T))]
    exact ae_restrict_mem measurableSet_Ioo
  have hBounds (t:ℝ) (ht:t∈Ioo (0:ℝ) T):
      Summable (fun m=>weight (β t) 1 m*‖q t m‖) ∧
      wienerNorm (β t) 1 (q t)≤C*η^2*(wienerNorm (β t) 2 (z t)+wienerNorm (β t) 1 (z t)+Δ t):=by
    have hs:=Ioo_subset_Icc_self ht
    have hb:=WienerDifferenceRadiusBounds.source_bound hA0 hJ0 hδ hρ hρmax (hrange t hs).2 (hrange t hs).1 hε
      (g t) (h t) (hgs t hs) (hhs t hs) (hgl t ht) (hhl t ht) (hgr t ht) (hhr t ht)
      (hS t ht) (hU t ht) (hV t ht) (hW t ht) (hdivV t ht) (hcurlV t ht) (hdivW t ht) (hcurlW t ht)
      hR (hballV t ht) (hballW t ht) (fun x hx=>(hA t ht x hx).trans (hAcurrent t ht))
      (hDelta t ht) hη hηR hη1 (hG t hs) (hH t hs)
    exact hb.2
  have hqAE (m:ℤ):AEStronglyMeasurable (fun t=>q t m) ((volume:Measure ℝ).restrict (Icc 0 T)):=by
    rw [←Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ:=(volume:Measure ℝ)) (a:=0) (b:=T))]
    exact (WienerOriginalDifferenceDynamics.remainder_continuous hρ hρmax hη hR hηR hg hh hgsI hhsI hgl hhl hgr hhr hg2 hh2
      hS hU hV hW hdivV hcurlV hdivW hcurlW hballV hballW hA hB hODEg hODEh m).aestronglyMeasurable measurableSet_Ioo
  have hQmeas:AEStronglyMeasurable (fun t=>wienerNorm (β t) 1 (q t)) ((volume:Measure ℝ).restrict (Icc 0 T)):=by
    have hw (m:ℤ):Measurable (fun t:ℝ=>weight (β t) 1 m):=by dsimp only [β];unfold weight;fun_prop
    exact (AEMeasurable.tsum (fun m=>(hw m).aemeasurable.mul (hqAE m).aemeasurable.norm)).aestronglyMeasurable
  have hQI:IntervalIntegrable (fun t=>wienerNorm (β t) 1 (q t)) volume 0 T:=by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    have hMajor:=((hD2I.add hD1I).add hDeltaI).const_mul (C*η^2)
    apply ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hMajor).mono' hQmeas
    filter_upwards [hInterior] with t ht
    have hn:0≤wienerNorm (β t) 1 (q t):=tsum_nonneg (fun m=>mul_nonneg (weight_pos _ _ m).le (norm_nonneg _))
    rw [Real.norm_of_nonneg hn]
    exact (hBounds t ht).2
  have hSub {a d:ℝ} (ha:a∈Icc (0:ℝ) T) (hd:d∈Icc a T):uIcc a d⊆uIcc (0:ℝ) T:=by
    rw [uIcc_of_le hd.1,uIcc_of_le hT]
    exact Icc_subset_Icc ha.1 hd.2
  have hClosed:∀a∈Icc (0:ℝ) T,∀d∈Icc a T,
      wienerNorm (β d) 1 (z d)+((2/3:ℝ)*v)*(∫t in a..d,wienerNorm (β t) 2 (z t))≤
        wienerNorm (β a) 1 (z a)+∫t in a..d,wienerNorm (β t) 1 (q t):=by
    apply EndpointIntegratedEnergy.extend hT hD1.2 hD2I hQI
    intro a ha d hd had
    have hsub:uIcc a d⊆Ioo (0:ℝ) T:=by
      rw [uIcc_of_le had]
      exact Icc_subset_Ioo ha.1 hd.2
    have hs:uIcc a d⊆uIcc (0:ℝ) T:=hSub (Ioo_subset_Icc_self ha) ⟨had,hd.2.le⟩
    have hE:=WienerOriginalDifferenceEnergy.source_energy hρ hρmax hη hR hηR hg hh hgsI hhsI hgl hhl hgr hhr hg2 hh2
      hS hU hV hW hdivV hcurlV hdivW hcurlW hballV hballW hA hB hODEg hODEh
      hA0 hJ0 hδ hε hη1 had hv hsub
      (fun t ht=>hAcurrent t (hsub ht)) (fun t ht=>hDelta t (hsub ht)) (hDeltaI.mono_set hs)
      (fun t ht=>hrange t (by simpa only [uIcc_of_le hT] using hs ht))
      (fun t ht=>hG t (by simpa only [uIcc_of_le hT] using hs ht))
      (fun t ht=>hH t (by simpa only [uIcc_of_le hT] using hs ht))
    exact hE.2.2.2
  have hAbsorbed:∀a∈Icc (0:ℝ) T,∀d∈Icc a T,
      wienerNorm (β d) 1 (z d)≤wienerNorm (β a) 1 (z a)+C*η^2*(∫t in a..d,wienerNorm (β t) 1 (z t)+Δ t):=by
    intro a ha d hd
    have hs:=hSub ha hd
    have hD2sub:=hD2I.mono_set hs
    have hD1sub:=hD1I.mono_set hs
    have hΔsub:=hDeltaI.mono_set hs
    have hQsub:=hQI.mono_set hs
    have hmaj:IntervalIntegrable (fun t=>C*η^2*(wienerNorm (β t) 2 (z t)+(wienerNorm (β t) 1 (z t)+Δ t))) volume a d:=
      (hD2sub.add (hD1sub.add hΔsub)).const_mul (C*η^2)
    have hm:∀ᵐt∂((volume:Measure ℝ).restrict (Icc a d)),
        wienerNorm (β t) 1 (q t)≤C*η^2*(wienerNorm (β t) 2 (z t)+(wienerNorm (β t) 1 (z t)+Δ t)):=by
      have hle:((volume:Measure ℝ).restrict (Icc a d))≤(volume:Measure ℝ).restrict (Icc 0 T):=
        Measure.restrict_mono (Icc_subset_Icc ha.1 hd.2) le_rfl
      filter_upwards [hInterior.filter_mono (ae_mono hle)] with t ht
      simpa only [add_assoc] using (hBounds t ht).2
    have hi:=intervalIntegral.integral_mono_ae_restrict hd.1 hQsub hmaj hm
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hD2sub (hD1sub.add hΔsub)] at hi
    have hn:0≤∫t in a..d,wienerNorm (β t) 2 (z t):=
      intervalIntegral.integral_nonneg_of_forall hd.1 (fun t=>tsum_nonneg (fun m=>mul_nonneg (weight_pos _ _ m).le (norm_nonneg _)))
    have habs:=mul_le_mul_of_nonneg_right hAbs hn
    have he:=hClosed a ha d hd
    linarith only [hi,habs,he]
  refine ⟨hD1.2,hD2I,hQI,hAbsorbed,?_⟩
  have hΔ0:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),0≤Δ t:=by
    filter_upwards [hInterior] with t ht
    have hz:(R:Plane)∈sphere (0:Plane) R:=by
      simp only [Metric.mem_sphere,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact (norm_nonneg _).trans (hDelta t ht (R:Plane) hz)
  have hResult:=ContinuousIntegratedGronwall.bound hT hCe hD1.2 (hDeltaI.const_mul (C*η^2))
    (hΔ0.mono (fun t ht=>mul_nonneg hCe ht)) ?_
  · intro t ht
    simpa only [intervalIntegral.integral_const_mul] using hResult t ht
  · intro t ht
    have hs:=hSub ⟨le_rfl,hT⟩ ht
    have hi1:=hD1I.mono_set hs
    have hiΔ:=hDeltaI.mono_set hs
    have he:=hAbsorbed 0 ⟨le_rfl,hT⟩ t ht
    rw [intervalIntegral.integral_add hi1 hiΔ] at he
    rw [intervalIntegral.integral_add (hi1.const_mul (C*η^2)) (hiΔ.const_mul (C*η^2)),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    linarith only [he]

end Source
end EulerLean.Patch.WienerClosedDifferenceComparison
