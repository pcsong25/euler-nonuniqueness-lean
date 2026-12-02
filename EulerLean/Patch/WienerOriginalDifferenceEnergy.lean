/-
Actual full original-variable difference energy, source PDF87--88.
Both genuine source equations give the finite inequalities. Fixed gaps,
actual coefficient C1 and true weighted series then prove continuity and
integrability before finite-band monotone convergence. The original
nonlinear rows, rather than forcing corrections, are compared. Only the
instantaneous translated field-gradient difference is integrated; no time
derivative of that difference or supplied energy law is used.

Larger moving-strip order1 caps remain explicit intermediate estimates
provided by the separate actual material bootstrap. No order2-smallness,
uniform lifetime or completed proportional estimate is assumed or claimed.
All conclusions here are on a genuine compact INTERIOR time interval.
-/
import EulerLean.Patch.WienerOriginalDifferenceDynamics
import EulerLean.Patch.WienerDifferenceRadiusBounds
import EulerLean.Patch.WienerInfiniteEnergy
import EulerLean.Patch.MovingWienerNormContinuity

noncomputable section
namespace EulerLean.Patch.WienerOriginalDifferenceEnergy
open Set Filter MeasureTheory Metric Euler WeightedWienerSpace CircularMultiplier WienerProjections
open WienerOriginalDifferenceDynamics WienerFiniteHighBand WienerRadiusRestriction
open scoped Topology
local notation "E"=>Space ℤ

theorem low_modes {ρ:ℝ} (hρ:0≤ρ) (η ε:ℝ) (g h:E) (hgl:low g=0) (hhl:low h=0)
    (V W:Plane→Plane) (b c:Plane) (m:ℤ) (hm:|(m:ℝ)|<2):
    coefficients (weight ρ 1) (g-h) m=0 ∧
      (WienerActualRhsDifference.nonlinear hρ η ε V b g-
        WienerActualRhsDifference.nonlinear hρ η ε W c h) m=0:=by
  have hn:¬2≤|(m:ℝ)|:=not_le.mpr hm
  have hmem:m∉lowSetᶜ:=fun h=>hn ((mem_high_iff m).mp h)
  have hlow:m∈lowSet:=by simpa only [mem_compl_iff,not_not] using hmem
  have hgHigh:high g=g:=by simpa only [hgl,zero_add] using low_add_high g
  have hhHigh:high h=h:=by simpa only [hhl,zero_add] using low_add_high h
  have hgz:=coefficients_high (weight ρ 1) g m
  have hhz:=coefficients_high (weight ρ 1) h m
  rw [hgHigh,if_neg hn] at hgz
  rw [hhHigh,if_neg hn] at hhz
  constructor
  · simp only [WienerTimeFourierLimit.coefficients_sub,Pi.sub_apply,hgz,hhz,sub_self]
  · simp only [WienerActualRhsDifference.nonlinear,Pi.sub_apply,Pi.add_apply,
      ChartAreaNormalRemainder.reduced_low_zero hρ ε g m hlow,
      ChartAreaNormalRemainder.reduced_low_zero hρ ε h m hlow,
      ChartAreaNormalRemainder.highCoefficients,indicator_of_notMem hmem,zero_add,sub_self]

section Source
variable {ρ η ε T R:ℝ} (hρ:0≤ρ) (hρmax:ρ≤1/4) (hη:0<η) (hR:0<R) (hηR:η≤R/4)
variable {g h:ℝ→E} {b c:ℝ→Plane} {V W:ℝ→Plane→Plane} {S U:ℝ→Set Plane} {A B:ℝ→ℝ}
variable (hg:ContDiffOn ℝ 1 g (Ioo 0 T)) (hh:ContDiffOn ℝ 1 h (Ioo 0 T))
variable (hgs:∀t∈Ioo (0:ℝ) T,‖g t‖≤1/64) (hhs:∀t∈Ioo (0:ℝ) T,‖h t‖≤1/64)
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
include hg hh in
 theorem coefficient_ac {a d:ℝ} (hsub:uIcc a d⊆Ioo (0:ℝ) T) (m:ℤ):
    AbsolutelyContinuousOnInterval (fun s=>coefficients (weight ρ 1) (g s-h s) m) a d:=by
  have hx:ContDiffOn ℝ 1 (fun s=>coefficients (weight ρ 1) (g s-h s) m) (uIcc a d):=
    ((coefficientCLM (weight ρ 1) m).restrictScalars ℝ).contDiff.comp_contDiffOn ((hg.sub hh).mono hsub)
  exact hx.absolutelyContinuousOnInterval

include hρmax hη hR hηR hgs hhs hgl hhl hgr hhr hg2 hh2 hS hU hV hW hdivV hcurlV hdivW hcurlW
include hballV hballW hA hB hODEg hODEh

include hg hh in
 theorem source_energy {A₀ J δ ρ₀ v:ℝ} (hA0:0≤A₀) (hJ0:0≤J) (hδ:0<δ)
    (hε:ε^2=1) (hη1:η≤1) {a d:ℝ} (had:a≤d) (hv:0≤v)
    (hsub:uIcc a d⊆Ioo (0:ℝ) T)
    (hAcurrent:∀t∈uIcc a d,A t≤A₀) {Δ:ℝ→ℝ}
    (hDelta:∀t∈uIcc a d,∀z∈sphere (0:Plane) R,
      ‖fderiv ℝ (V t) (b t+z)-fderiv ℝ (W t) (c t+z)‖≤Δ t)
    (hDeltaI:IntervalIntegrable Δ volume a d)
    (hrange:∀t∈uIcc a d,0≤ρ₀-v*t-δ ∧ ρ₀-v*t≤ρ)
    (hG:∀t∈uIcc a d,wienerNorm (ρ₀-v*t) 1 (coefficients (weight ρ 1) (g t))≤J*η^2)
    (hH:∀t∈uIcc a d,wienerNorm (ρ₀-v*t) 1 (coefficients (weight ρ 1) (h t))≤J*η^2):
    let z:=fun t=>coefficients (weight ρ 1) (g t-h t)
    let q:=remainder hρ η ε g h b c V W
    let β:=fun t=>ρ₀-v*t-δ
    ContinuousOn (fun t=>wienerNorm (β t) 1 (z t)) (uIcc a d) ∧
      IntervalIntegrable (fun t=>wienerNorm (β t) 2 (z t)) volume a d ∧
      IntervalIntegrable (fun t=>wienerNorm (β t) 1 (q t)) volume a d ∧
      wienerNorm (β d) 1 (z d)+((2/3:ℝ)*v)*(∫t in a..d,wienerNorm (β t) 2 (z t))≤
        wienerNorm (β a) 1 (z a)+∫t in a..d,wienerNorm (β t) 1 (q t):=by
  dsimp only
  let z:ℝ→ℤ→ℂ:=fun t=>coefficients (weight ρ 1) (g t-h t)
  let q:ℝ→ℤ→ℂ:=remainder hρ η ε g h b c V W
  let β:ℝ→ℝ:=fun t=>ρ₀-v*t-δ
  let γ:ℝ:=ρ-δ/2
  have hγ:γ<ρ:=by dsimp only [γ];linarith only [hδ]
  have hβγ:∀t∈uIcc a d,β t≤γ:=by
    intro t ht
    dsimp only [β,γ]
    linarith only [(hrange t ht).2,hδ]
  have hMid:(γ+ρ)/2<ρ:=by linarith only [hγ]
  have hγMid:γ<(γ+ρ)/2:=by linarith only [hγ]
  have hzCont (m:ℤ):ContDiffOn ℝ 1 (fun t=>z t m) (Ioo 0 T):=
    ((coefficientCLM (weight ρ 1) m).restrictScalars ℝ).contDiff.comp_contDiffOn (hg.sub hh)
  have hzSmall (t:ℝ) (ht:t∈uIcc a d):‖g t-h t‖≤1/32:=by
    have hh:=norm_sub_le (g t) (h t)
    linarith only [hh,hgs t (hsub ht),hhs t (hsub ht)]
  have hSumρ (t:ℝ) (ht:t∈uIcc a d):Summable (fun m=>weight ρ 1 m*‖z t m‖):=
    summable_coefficients (weight_pos ρ 1) (g t-h t)
  have hNρ (t:ℝ) (ht:t∈uIcc a d):wienerNorm ρ 1 (z t)≤1/32:=by
    rw [←norm_eq_wienerNorm]
    exact hzSmall t ht
  have hD1:=MovingWienerNormContinuity.continuousOn_norm hγ 1 hSumρ hNρ
    (fun m=>(hzCont m).continuousOn.mono hsub) (by dsimp only [β];fun_prop) hβγ
  have hSumMid (t:ℝ) (ht:t∈uIcc a d):Summable (fun m=>weight ((γ+ρ)/2) 2 m*‖z t m‖):=
    (WienerDerivativeGain.output_weighted_summability hMid 1 (g t-h t)).1
  have hNMid (t:ℝ) (ht:t∈uIcc a d):wienerNorm ((γ+ρ)/2) 2 (z t)≤
      WienerDerivativeGain.gainConstant ((γ+ρ)/2) ρ*(1/32):=by
    exact (WienerDerivativeGain.output_weighted_summability hMid 1 (g t-h t)).2.trans
      (mul_le_mul_of_nonneg_left (hzSmall t ht) (WienerDerivativeGain.gainConstant_pos hMid).le)
  have hD2:=MovingWienerNormContinuity.continuousOn_norm hγMid 2 hSumMid hNMid
    (fun m=>(hzCont m).continuousOn.mono hsub) (by dsimp only [β];fun_prop) hβγ
  have hD1I:IntervalIntegrable (fun t=>wienerNorm (β t) 1 (z t)) volume a d:=hD1.2.intervalIntegrable
  have hD2I:IntervalIntegrable (fun t=>wienerNorm (β t) 2 (z t)) volume a d:=hD2.2.intervalIntegrable
  have hBounds (t:ℝ) (ht:t∈uIcc a d):
      Summable (fun m=>weight (β t) 1 m*‖q t m‖) ∧
      wienerNorm (β t) 1 (q t)≤WienerDifferenceRadiusBounds.boundConstant A₀ J δ*η^2*
        (wienerNorm (β t) 2 (z t)+wienerNorm (β t) 1 (z t)+Δ t):=by
    have hs:=hsub ht
    have hh:=WienerDifferenceRadiusBounds.source_bound hA0 hJ0 hδ hρ hρmax (hrange t ht).2 (hrange t ht).1 hε
      (g t) (h t) (hgs t hs) (hhs t hs) (hgl t hs) (hhl t hs) (hgr t hs) (hhr t hs)
      (hS t hs) (hU t hs) (hV t hs) (hW t hs) (hdivV t hs) (hcurlV t hs) (hdivW t hs) (hcurlW t hs)
      hR (hballV t hs) (hballW t hs) (fun x hx=>(hA t hs x hx).trans (hAcurrent t ht))
      (hDelta t ht) hη hηR hη1 (hG t ht) (hH t ht)
    exact hh.2
  have hqCont (m:ℤ):ContinuousOn (fun t=>q t m) (uIcc a d):=
    (WienerOriginalDifferenceDynamics.remainder_continuous hρ hρmax hη hR hηR hg hh hgs hhs hgl hhl hgr hhr hg2 hh2
      hS hU hV hW hdivV hcurlV hdivW hcurlW hballV hballW hA hB hODEg hODEh m).mono hsub
  have hQmeas:AEStronglyMeasurable (fun t=>wienerNorm (β t) 1 (q t))
      ((volume:Measure ℝ).restrict (uIoc a d)):=by
    have hw (m:ℤ):Measurable (fun t:ℝ=>weight (β t) 1 m):=by dsimp only [β];unfold weight;fun_prop
    exact (AEMeasurable.tsum (fun m=>(hw m).aemeasurable.mul
      (((hqCont m).aestronglyMeasurable measurableSet_uIcc).mono_measure (Measure.restrict_mono uIoc_subset_uIcc le_rfl)).aemeasurable.norm)).aestronglyMeasurable
  have hQI:IntervalIntegrable (fun t=>wienerNorm (β t) 1 (q t)) volume a d:=by
    have hMajor:=((hD2I.add hD1I).add hDeltaI).const_mul (WienerDifferenceRadiusBounds.boundConstant A₀ J δ*η^2)
    apply hMajor.mono_fun hQmeas
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have hn:0≤wienerNorm (β t) 1 (q t):=tsum_nonneg (fun m=>mul_nonneg (weight_pos _ _ m).le (norm_nonneg _))
    rw [Real.norm_of_nonneg hn]
    exact (hBounds t (uIoc_subset_uIcc ht)).2.trans (le_abs_self _)
  have hFinite (N:ℕ) (k:ℕ):IntervalIntegrable (fun t=>∑m∈band N,weight (β t) k m*‖z t m‖) volume a d:=by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_finsetSum
    intro m hm
    have hw:ContinuousOn (fun t:ℝ=>weight (β t) k m) (uIcc a d):=by dsimp only [β];unfold weight;fun_prop
    exact hw.mul ((hzCont m).continuousOn.mono hsub).norm
  have hFiniteQ (N:ℕ):IntervalIntegrable (fun t=>WienerMovingRadiusRate.energy (band N) (β t) (q t)) volume a d:=by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_finsetSum
    intro m hm
    have hw:ContinuousOn (fun t:ℝ=>weight (β t) 1 m) (uIcc a d):=by dsimp only [β];unfold weight;fun_prop
    exact hw.mul (hqCont m).norm
  have hIcc:Icc a d=uIcc a d:=(uIcc_of_le had).symm
  have hLow (t:ℝ) (ht:t∈Icc a d) (m:ℤ) (hm:|(m:ℝ)|<2):z t m=0 ∧ q t m=0:=
    low_modes hρ η ε (g t) (h t) (hgl t (hsub (hIcc ▸ ht))) (hhl t (hsub (hIcc ▸ ht)))
      (V t) (W t) (b t) (c t) m hm
  refine ⟨hD1.2,hD2I,hQI,?_⟩
  have hFinal:=WienerInfiniteEnergy.integrated_energy_limit (ρ₀:=ρ₀-δ) (v:=v) had z q
    (fun t ht=>by simpa only [β,sub_right_comm ρ₀ δ] using hD1.1 t (hIcc ▸ ht))
    (fun t ht=>by simpa only [β,sub_right_comm ρ₀ δ] using hD2.1 t (hIcc ▸ ht))
    (fun t ht=>by simpa only [β,sub_right_comm ρ₀ δ] using (hBounds t (hIcc ▸ ht)).1)
    (fun t ht m hm=>(hLow t ht m hm).1) (fun t ht m hm=>(hLow t ht m hm).2)
    (by simpa only [β,sub_right_comm ρ₀ δ] using fun N=>hFinite N 2)
    (by simpa only [β,sub_right_comm ρ₀ δ] using hFiniteQ)
    (by simpa only [β,sub_right_comm ρ₀ δ] using hD2I)
    (by simpa only [β,sub_right_comm ρ₀ δ] using hQI) ?_
  · simpa only [β,sub_right_comm ρ₀ δ] using hFinal
  · intro N
    have hF:=WienerOriginalDifferenceDynamics.integrated_dissipation hρ hρmax hη hR hηR hg hh hgs hhs hgl hhl hgr hhr hg2 hh2
      hS hU hV hW hdivV hcurlV hdivW hcurlW hballV hballW hA hB hODEg hODEh (band N)
      (fun m hm=>((mem_band_iff N m).mp hm).1) (ρ₀:=ρ₀-δ) had hv hsub
    exact hF

end Source
end EulerLean.Patch.WienerOriginalDifferenceEnergy
