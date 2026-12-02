import EulerLean.Vortex.SourceSectionDelayPrimitive
import EulerLean.Foundation.LocalACScalarComposition

/-! Integration of the section-delay correction throughout the closed saddle
box. Extending its continuous integrand by its endpoint values handles a
trajectory touching either face, using the same manuscript primitive there. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.ClosedSectionDelayPath
open Set Filter MeasureTheory SourceSectionDelayPrimitive
open scoped Topology Interval

private theorem extension : ∃F:ℝ→ℝ,ContDiff ℝ 1 F ∧
    (∀u∈Icc (-(1:ℝ)/16) (1/16),F u=Q u) ∧
    ∀u∈Icc (-(1:ℝ)/16) (1/16),HasDerivAt F (D u) u := by
  let J:=Icc (-(1:ℝ)/16) (1/16)
  have hl:-(1:ℝ)/16≤1/16:=by norm_num
  let g:ℝ→ℝ:=fun x=>D (projIcc _ _ hl x)
  let F:ℝ→ℝ:=fun u=>∫x in (0:ℝ)..u,g x
  have hg:Continuous g:=(continuousOn_iff_continuous_domRestrict.mp continuousOn_D).comp continuous_projIcc
  have hgD {u:ℝ} (hu:u∈J):g u=D u:=by simp only [g,projIcc_of_mem hl hu]
  have hj (u:ℝ):HasDerivAt F (g u) u:=intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  refine ⟨F,contDiff_one_iff_deriv.mpr ⟨fun u=>(hj u).differentiableAt,hg.congr (fun u=>(hj u).deriv.symm)⟩,?_,?_⟩
  · intro u hu
    apply intervalIntegral.integral_congr
    exact fun x hx=>hgD (ordConnected_Icc.uIcc_subset (by norm_num) hu hx)
  · exact fun u hu=>(hj u).congr_deriv (hgD hu)

theorem exists_bound : ∃ C:ℝ,1≤C ∧
    ∀ {S:ℝ},0≤S→∀p q:ℝ→SourceSaddleRateDifference.Shape,
    ContinuousOn p (Icc (0:ℝ) S)→ContinuousOn q (Icc (0:ℝ) S)→
    (∀s∈Icc (0:ℝ) S,p s∈smallSaddleBox ∧ q s∈smallSaddleBox)→
    AbsolutelyContinuousOnInterval (fun s=>(p s).2.1) 0 S→
    let U:=fun s=>(p s).2.1
    let rate:=fun s=>SourceSaddleRateDifference.effectiveRate (p s) (q s)
    let residual:=fun s=>deriv U s-coordinateRate (p s)*U s
    let cost:=fun s=>|(p s).1-1| +|(p s).2.2| +|residual s| +|(q s).2.1|
    IntervalIntegrable residual volume 0 S ∧ IntervalIntegrable cost volume 0 S ∧
    AbsolutelyContinuousOnInterval (fun s=>Q (U s)) 0 S ∧
    ∀a∈Icc (0:ℝ) S,∀b∈Icc a S,
      |(∫v in a..b,rate v-lambda)-(Q (U b)-Q (U a))| ≤C*(∫v in a..b,cost v) := by
  obtain ⟨Ci,hCi,hInternal⟩:=SourceSectionDelayPrimitive.exists_internal_bound
  obtain ⟨Ca,hCa,hColumns⟩:=SourceSaddleRateDifference.exists_bound
  refine ⟨Ci+Ca,by linarith,?_⟩
  intro S hS p q hp hq hBox hUAC
  dsimp only
  let U:=fun s=>(p s).2.1
  let rate:=fun s=>SourceSaddleRateDifference.effectiveRate (p s) (q s)
  let residual:=fun s=>deriv U s-coordinateRate (p s)*U s
  let cost:=fun s=>|(p s).1-1| +|(p s).2.2| +|residual s| +|(q s).2.1|
  have haC:ContinuousOn (fun s=>coordinateRate (p s)) (Icc (0:ℝ) S) := by
    intro s hs
    have hb:=(hBox s hs).1
    have hC:ContinuousAt coordinateRate (p s) :=
      (coordinateRate_smallChart_smooth_pos (p s).1 (p s).2.1 (p s).2.2
        (abs_le.mpr ⟨by linarith [hb.1.1],by linarith [hb.1.2]⟩)
        (abs_le.mpr ⟨by linarith [hb.2.1.1],hb.2.1.2⟩)
        (abs_le.mpr ⟨by linarith [hb.2.2.1],hb.2.2.2⟩)).1.continuousAt
    exact hC.comp_continuousWithinAt (hp s hs)
  have hRateC:ContinuousOn rate (Icc (0:ℝ) S) := by
    have hh:=SourceSaddleRateDifference.continuousOn_effectiveRate.comp (hp.prodMk hq) hBox
    simpa only [rate,Function.uncurry] using! hh
  have hUC:ContinuousOn U (Icc (0:ℝ) S) := hp.snd.fst
  have hResidualI:IntervalIntegrable residual volume 0 S :=
    hUAC.intervalIntegrable_deriv.sub ((haC.mul hUC).intervalIntegrable_of_Icc hS)
  have hCostI:IntervalIntegrable cost volume 0 S :=
    (((((hp.fst.sub continuousOn_const).abs).add hp.snd.snd.abs).intervalIntegrable_of_Icc hS).add
      hResidualI.norm).add (hq.snd.fst.abs.intervalIntegrable_of_Icc hS)
  obtain ⟨F,hF,hFQ,hFD⟩:=extension
  have hu (t:ℝ) (ht:t∈Icc (0:ℝ) S):U t∈Icc (-(1:ℝ)/16) (1/16):=by
    have hh:=(hBox t ht).1.2.1
    exact ⟨by linarith only [hh.1],hh.2⟩
  have hfac:AbsolutelyContinuousOnInterval (fun t=>F (U t)) 0 S:=
    LocalACScalarComposition.comp_contDiffOn (φ:=F) (U:=univ) hUAC isOpen_univ hF.contDiffOn (fun _ _=>mem_univ _)
  have hac:AbsolutelyContinuousOnInterval (fun t=>Q (U t)) 0 S:=
    Patch.TransportMoment.absolutelyContinuousOnInterval_congr hfac (fun t ht=>hFQ _ (hu t (by simpa only [uIcc_of_le hS] using ht)))
  have hErrorI:IntervalIntegrable (fun s=>(rate s-lambda)-deriv (fun v=>F (U v)) s) volume 0 S :=
    ((hRateC.sub continuousOn_const).intervalIntegrable_of_Icc hS).sub hfac.intervalIntegrable_deriv
  have hAE:∀ᵐs∂(volume:Measure ℝ).restrict (Icc 0 S),
      |(rate s-lambda)-deriv (fun v=>F (U v)) s| ≤(Ci+Ca)*cost s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      hUAC.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self)] with s hs hd
    have hsU:s∈uIcc (0:ℝ) S := by simpa only [uIcc_of_le hS] using hs
    have hQJ:HasDerivAt (fun v=>F (U v)) (D (U s)*deriv U s) s :=
      (hFD _ (hu s hs)).comp s (hd hsU).hasDerivAt
    rw [hQJ.deriv]
    have hi:=hInternal (p s) (hBox s hs).1 (residual s)
    have he:coordinateRate (p s)*U s+residual s=deriv U s := by dsimp only [residual];ring
    change |coordinateRate (p s)-lambda-D (U s)*(coordinateRate (p s)*U s+residual s)| ≤_ at hi
    rw [he] at hi
    have hqB:=((hColumns (p s) (hBox s hs).1 (q s) (hBox s hs).2).2.2).1
    have hId:rate s-lambda-D (U s)*deriv U s=
        (coordinateRate (p s)-lambda-D (U s)*deriv U s)+(rate s-coordinateRate (p s)) := by ring
    rw [hId]
    apply ((abs_add_le _ _).trans (add_le_add hi hqB)).trans
    dsimp only [cost]
    nlinarith only [hCi,hCa,abs_nonneg ((p s).1-1),abs_nonneg (p s).2.2,
      abs_nonneg (residual s),abs_nonneg (q s).2.1]
  refine ⟨hResidualI,hCostI,hac,?_⟩
  intro a ha b hb
  have hsub:uIcc a b⊆uIcc (0:ℝ) S := by
    simpa only [uIcc_of_le hb.1,uIcc_of_le hS] using Icc_subset_Icc ha.1 hb.2
  have hInt:=intervalIntegral.integral_mono_ae_restrict hb.1
    ((hErrorI.mono_set hsub).norm) ((hCostI.mono_set hsub).const_mul (Ci+Ca))
    (hAE.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc ha.1 hb.2) le_rfl)))
  rw [intervalIntegral.integral_const_mul] at hInt
  have hIdentity:(∫v in a..b,(rate v-lambda)-deriv (fun v=>F (U v)) v)=
      (∫v in a..b,rate v-lambda)-(Q (U b)-Q (U a)) := by
    rw [intervalIntegral.integral_sub (f:=fun v=>rate v-lambda) (g:=fun v=>deriv (fun w=>F (U w)) v)
      ((hRateC.sub continuousOn_const).intervalIntegrable_of_Icc hS |>.mono_set hsub)
      (hfac.intervalIntegrable_deriv.mono_set hsub),(hfac.mono hsub).integral_deriv_eq_sub, hFQ _ (hu b ⟨ha.1.trans hb.1,hb.2⟩),hFQ _ (hu a ha)]
  rw [←hIdentity]
  exact (intervalIntegral.abs_integral_le_integral_abs hb.1).trans hInt


end EulerLean.Vortex.ClosedSectionDelayPath
