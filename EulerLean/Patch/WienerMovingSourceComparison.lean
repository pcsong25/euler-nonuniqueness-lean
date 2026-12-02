/-
Actual original-variable comparison on MOVING available strips, source
PDF87--88. A low stored coefficient model supplies only the original
coefficient jets/C0; no fixed HIGHER radius or higher Banach C1 path is
assumed. Genuine higher moving weighted sums and order1 caps reconstruct
the SAME physical charts pointwise above the base model. The fixed gap
then gives true lower order2 summability and continuous lower norms.
Actual nonlinear rows and their source bounds give full forcing-I before
finite-band limits and endpoint passage. High-mode dissipation absorbs
order2, then true integral Gronwall proves the comparison with Delta alone.
The actual source ODEs and larger-strip caps are prior material outputs;
no producer, uniform continuation or completed source3.4 claim is made.
-/
import EulerLean.Patch.WienerOriginalDifferenceEnergy
import EulerLean.Patch.WienerAboveBaseDifferenceBounds
import EulerLean.Patch.WienerMovingDifferenceContinuity
import EulerLean.Foundation.EndpointIntegratedEnergy
import EulerLean.Foundation.ContinuousIntegratedGronwall

noncomputable section
namespace EulerLean.Patch.WienerMovingSourceComparison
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
    (hrange:∀t∈Icc (0:ℝ) T,0≤ρ₀-v*t-δ ∧ ρ≤ρ₀-v*t ∧ ρ₀-v*t≤1/4)
    (hGSum:∀t∈Icc (0:ℝ) T,Summable (fun m=>weight (ρ₀-v*t) 1 m*‖coefficients (weight ρ 1) (g t) m‖))
    (hHSum:∀t∈Icc (0:ℝ) T,Summable (fun m=>weight (ρ₀-v*t) 1 m*‖coefficients (weight ρ 1) (h t) m‖))
    (hG:∀t∈Icc (0:ℝ) T,wienerNorm (ρ₀-v*t) 1 (coefficients (weight ρ 1) (g t))≤J*η^2)
    (hH:∀t∈Icc (0:ℝ) T,wienerNorm (ρ₀-v*t) 1 (coefficients (weight ρ 1) (h t))≤J*η^2)
    (hSmall:J*η^2≤1/64)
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
  let C:ℝ:=WienerDifferenceRadiusBounds.boundConstant A₀ J δ
  have hC:0≤C:=zero_le_one.trans (WienerDifferenceRadiusBounds.one_le_boundConstant hA0 hJ0 hδ)
  have hCe:0≤C*η^2:=mul_nonneg hC (sq_nonneg η)
  have hgc (m:ℤ):ContinuousOn (fun t=>coefficients (weight ρ 1) (g t) m) (Icc 0 T):=
    ((coefficientCLM (weight ρ 1) m).restrictScalars ℝ).continuous.comp_continuousOn hgC
  have hhc (m:ℤ):ContinuousOn (fun t=>coefficients (weight ρ 1) (h t) m) (Icc 0 T):=
    ((coefficientCLM (weight ρ 1) m).restrictScalars ℝ).continuous.comp_continuousOn hhC
  have hzC (m:ℤ):ContinuousOn (fun t=>z t m) (Icc 0 T):=
    ((coefficientCLM (weight ρ 1) m).restrictScalars ℝ).continuous.comp_continuousOn (hgC.sub hhC)
  have hProps:=WienerMovingDifferenceContinuity.interval_properties hT hδ hGSum hHSum hG hH hgc hhc
    (r:=β) (by dsimp only [β];fun_prop) (fun t _=>by dsimp only [β];linarith)
  simp only [←WienerTimeFourierLimit.coefficients_sub] at hProps
  have hD1C:ContinuousOn (fun t=>wienerNorm (β t) 1 (z t)) (Icc 0 T):=hProps.2.1
  have hD2C:ContinuousOn (fun t=>wienerNorm (β t) 2 (z t)) (Icc 0 T):=hProps.2.2.1
  have hD1I:IntervalIntegrable (fun t=>wienerNorm (β t) 1 (z t)) volume 0 T:=hProps.2.2.2.1
  have hD2I:IntervalIntegrable (fun t=>wienerNorm (β t) 2 (z t)) volume 0 T:=hProps.2.2.2.2
  have hgsI:∀t∈Ioo (0:ℝ) T,‖g t‖≤1/64:=fun t ht=>hgs t (Ioo_subset_Icc_self ht)
  have hhsI:∀t∈Ioo (0:ℝ) T,‖h t‖≤1/64:=fun t ht=>hhs t (Ioo_subset_Icc_self ht)
  have hInterior:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),t∈Ioo (0:ℝ) T:=by
    rw [←Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ:=(volume:Measure ℝ)) (a:=0) (b:=T))]
    exact ae_restrict_mem measurableSet_Ioo
  have hBounds (t:ℝ) (ht:t∈Ioo (0:ℝ) T):
      Summable (fun m=>weight (β t) 1 m*‖q t m‖) ∧
      wienerNorm (β t) 1 (q t)≤C*η^2*(wienerNorm (β t) 2 (z t)+wienerNorm (β t) 1 (z t)+Δ t):=by
    have hs:=Ioo_subset_Icc_self ht
    have hb:=WienerAboveBaseDifferenceBounds.source_bound hA0 hJ0 hδ hρ (hrange t hs).2.1
      (hrange t hs).2.2 (hrange t hs).1 hε (g t) (h t)
      (hgl t ht) (hhl t ht) (hgr t ht) (hhr t ht) (hGSum t hs) (hHSum t hs)
      (hS t ht) (hU t ht) (hV t ht) (hW t ht) (hdivV t ht) (hcurlV t ht) (hdivW t ht) (hcurlW t ht)
      hR (hballV t ht) (hballW t ht) (fun x hx=>(hA t ht x hx).trans (hAcurrent t ht))
      (hDelta t ht) hη hηR hη1 (hG t hs) (hH t hs) hSmall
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
    apply EndpointIntegratedEnergy.extend hT hD1C hD2I hQI
    intro a ha d hd had
    have hsub:uIcc a d⊆Ioo (0:ℝ) T:=by
      rw [uIcc_of_le had]
      exact Icc_subset_Ioo ha.1 hd.2
    have hs:uIcc a d⊆uIcc (0:ℝ) T:=hSub (Ioo_subset_Icc_self ha) ⟨had,hd.2.le⟩
    have hsC:uIcc a d⊆Icc (0:ℝ) T:=by simpa only [uIcc_of_le hT] using hs
    have hFiniteD (N:ℕ):IntervalIntegrable (fun t=>∑m∈WienerFiniteHighBand.band N,weight (β t) 2 m*‖z t m‖) volume a d:=by
      apply ContinuousOn.intervalIntegrable
      apply continuousOn_finsetSum
      intro m hm
      have hw:ContinuousOn (fun t:ℝ=>weight (β t) 2 m) (uIcc a d):=by dsimp only [β];unfold weight;fun_prop
      exact hw.mul ((hzC m).mono hsC).norm
    have hFiniteQ (N:ℕ):IntervalIntegrable (fun t=>WienerMovingRadiusRate.energy (WienerFiniteHighBand.band N) (β t) (q t)) volume a d:=by
      apply ContinuousOn.intervalIntegrable
      apply continuousOn_finsetSum
      intro m hm
      have hw:ContinuousOn (fun t:ℝ=>weight (β t) 1 m) (uIcc a d):=by dsimp only [β];unfold weight;fun_prop
      have hc:ContinuousOn (fun t=>q t m) (Ioo 0 T):=
        WienerOriginalDifferenceDynamics.remainder_continuous hρ hρmax hη hR hηR hg hh hgsI hhsI hgl hhl hgr hhr hg2 hh2
          hS hU hV hW hdivV hcurlV hdivW hcurlW hballV hballW hA hB hODEg hODEh m
      exact hw.mul (hc.mono hsub).norm
    have hIcc:Icc a d=uIcc a d:=(uIcc_of_le had).symm
    have hLow (t:ℝ) (ht:t∈Icc a d) (m:ℤ) (hm:|(m:ℝ)|<2):z t m=0 ∧ q t m=0:=
      WienerOriginalDifferenceEnergy.low_modes hρ η ε (g t) (h t)
        (hgl t (hsub (hIcc ▸ ht))) (hhl t (hsub (hIcc ▸ ht))) (V t) (W t) (b t) (c t) m hm
    have hFinal:=WienerInfiniteEnergy.integrated_energy_limit (ρ₀:=ρ₀-δ) (v:=v) had z q
      (fun t ht=>by simpa only [β,sub_right_comm ρ₀ δ] using (hProps.1 t (hsC (hIcc ▸ ht))).1)
      (fun t ht=>by simpa only [β,sub_right_comm ρ₀ δ] using (hProps.1 t (hsC (hIcc ▸ ht))).2)
      (fun t ht=>by simpa only [β,sub_right_comm ρ₀ δ] using (hBounds t (hsub (hIcc ▸ ht))).1)
      (fun t ht m hm=>(hLow t ht m hm).1) (fun t ht m hm=>(hLow t ht m hm).2)
      (by simpa only [β,sub_right_comm ρ₀ δ] using hFiniteD)
      (by simpa only [β,sub_right_comm ρ₀ δ] using hFiniteQ)
      (by simpa only [β,sub_right_comm ρ₀ δ] using hD2I.mono_set hs)
      (by simpa only [β,sub_right_comm ρ₀ δ] using hQI.mono_set hs) ?_
    · simpa only [β,sub_right_comm ρ₀ δ] using hFinal
    · intro N
      exact WienerOriginalDifferenceDynamics.integrated_dissipation hρ hρmax hη hR hηR hg hh hgsI hhsI hgl hhl hgr hhr hg2 hh2
        hS hU hV hW hdivV hcurlV hdivW hcurlW hballV hballW hA hB hODEg hODEh (WienerFiniteHighBand.band N)
        (fun m hm=>((WienerFiniteHighBand.mem_band_iff N m).mp hm).1) (ρ₀:=ρ₀-δ) had hv hsub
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
  refine ⟨hD1C,hD2I,hQI,hAbsorbed,?_⟩
  have hΔ0:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),0≤Δ t:=by
    filter_upwards [hInterior] with t ht
    have hz:(R:Plane)∈sphere (0:Plane) R:=by
      simp only [Metric.mem_sphere,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact (norm_nonneg _).trans (hDelta t ht (R:Plane) hz)
  have hResult:=ContinuousIntegratedGronwall.bound hT hCe hD1C (hDeltaI.const_mul (C*η^2))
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
end EulerLean.Patch.WienerMovingSourceComparison
