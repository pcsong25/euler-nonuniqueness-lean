import EulerLean.Patch.ReceiverWeightPrice
import EulerLean.Patch.BootstrapMeasuredChartPaths
import EulerLean.Patch.BootstrapWeightedChartDifference
import EulerLean.Patch.BootstrapSectionDelayIntegral
import EulerLean.Patch.BootstrapNormalizedSourceData
import EulerLean.Patch.BootstrapChartClock

/-! Quantitative replacement of the actual receiver weight on p. 58.
The physical donor time fixes the origin, and the full shape bounds come
from the current common interval, including its quiet reference history. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapMeasuredWeightPrice
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapChartMaterial SourceNormalizationJetsC1
open BootstrapOutgoingPairReference CurrentWeightedDifferenceIntegral ReceiverCoefficient
open HierarchyQuietSelectedLowerCoordinateC1 HierarchySourceCurrentWeightedDefectC1 BootstrapReceiverEquation

theorem eventually_on_prefix {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (hK:16≤C.Kout) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) :
    ∃c>(0:ℝ),c≤1 ∧ ∃J≥(0:ℝ),∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te S:ℝ},
      Regime C B r h H → n<N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S →
      let T:=time te (tau q L n) S
      T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
      ∀ψ:ℝ,let f:=actualForcing (normalizedShift r) (timeRatio q L n) ψ
      let e:=fun s=>(weight (nativeRate h n te) s-Real.exp (-lambda*s))*f s
      IntegrableOn e (Icc 0 S) ∧ (∫s in 0..S,|e s|)≤J*(D q L n)^(-c) := by
  let A:=max (2*C.CA) (2*C.CV)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hCV,hCA,_,_,hRef,_,_,_⟩:=hr.1
  have hA:0≤A:=(mul_nonneg (by norm_num:(0:ℝ)≤2) hCA.le).trans (le_max_left _ _)
  have hU:0≤2*B.Cw:=mul_nonneg (by norm_num) (hB.1.trans hB.2.1).le
  have orbit:=normalized_shift hr hK
  obtain ⟨C₀,hC₀,source⟩:=BootstrapNormalizedSourceData.exists_bound hK orbit
  obtain ⟨c,hc,hc1,J,hJ,price⟩:=ReceiverWeightPrice.eventually_price (normalizedShift r) h3 orbit.1 hC₀ source hA hRef.le hU
  obtain ⟨M,hM,paths⟩:=BootstrapMeasuredChartPaths.eventually_paths h3 C hr.1 hu hδ
  have hCs:=add_nonneg hB.2.2.2.2.2.2.2.2.2.1.le hr.1.2.2.2.2.2.2.2.1.le
  refine ⟨c,hc,hc1,J,hJ,?_⟩
  filter_upwards [price,paths,BootstrapChartClock.eventually_preentry_clock h3 C B hCs zero_lt_one,
    eventually_gt_atTop (0:ℝ)] with L price paths clock hL
  intro N n hq h H te S hg hn hd hS
  dsimp only
  intro hend hc ψ
  let τ:=tau q L n
  let w:=ReferenceBox.width q L n
  let t:=time te τ
  let p:=fun b s=>ActualReceiverShapeBounds.state q L n (canonicalTags h b) (t s)
  have hτ:0<τ:=tau_pos q L n
  have hw:0≤w:=add_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have he:=BootstrapOutgoingPairGeometry.entry_mem hg hn hd
  have hAge:te/τ≤1:=(clock hg hn te he (fun u hu=>(Option.some.inj (hd.symm.trans hu)).le)).le
  have ht (s:ℝ) (hs:s∈Icc (0:ℝ) S):t s∈Icc te (t S):=⟨le_add_of_nonneg_right (mul_nonneg hτ.le hs.1),
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)⟩
  have htH (s:ℝ) (hs:s∈Icc (0:ℝ) S):t s∈Icc (0:ℝ) H:=⟨he.1.trans (ht s hs).1,(ht s hs).2.trans hend⟩
  have ht1 (s:ℝ) (hs:s∈Icc (0:ℝ) S):t s∈Icc (0:ℝ) 1:=⟨(htH s hs).1,(htH s hs).2.trans hg.2.2.choose_spec.2.1.1.2⟩
  have chart (b:Fin 2) (s:ℝ) (hs:s∈Icc (0:ℝ) S):= (hg.2.2.choose_spec.2.1.2.2 b n hn.le _ (htH s hs)).2.2.2.2.1
    (BootstrapCoarserCharts.charts_on_prefix hc le_rfl (ht s hs).2 b)
  obtain ⟨Φ,G,hall⟩:=hg.2.2.choose_spec.2.2.2 n hn
  have hz:S∈Icc (0:ℝ) S:=⟨hS,le_rfl⟩
  have hat:=hall te (t S) (htH S hz) ⟨hn,hd,(ht S hz).1,hc⟩
  have hp:=(paths hg hn he.1 hS hend hc hat).1
  let z:=fun b s=>actualParameters q L (canonicalTags h b) n (Φ (Fin.last n) b) (t s)
  have heq (b:Fin 2) (s:ℝ) (hs:s∈Icc (0:ℝ) S):p b s=(z b s).1:=by
    dsimp only [z]
    rw [BootstrapCoarserParameterFlow.parameters_eq h h3 (ht1 s hs) b n _]
    exact canonical_shape_parameters h h3 b n _ (ht1 s hs) (chart b s hs).1
  have hcont (b:Fin 2):ContinuousOn (p b) (Icc (0:ℝ) S):=((hp b).1.fst).congr (heq b)
  have hbox (b:Fin 2):MapsTo (p b) (Icc (0:ℝ) S) smallSaddleBox:=fun s hs=>(heq b s hs).symm ▸ ((hp b).2 s hs).1
  have htag (b:Fin 2) (s:ℝ) (hs:s∈Icc (0:ℝ) S):p b s=ActualReceiverShapeBounds.state q L n (tags h b) (t s):=
    BootstrapSectionDelayIntegral.agrees h h3 b (ht1 s hs)
  have upper:=BootstrapWeightedChartDifference.upper hg hL hu hδ hn hd hS hend hc
  apply price n te S ψ he.1 hS hAge (p 1) (p 0) (hcont 1) (hcont 0) (hbox 1) (hbox 0)
  · intro s hs
    rw [htag 0 s hs]
    exact (chart 0 s hs).2.2.2.2.1 rfl
  · intro s hs
    rw [htag 1 s hs]
    have hcol:=chart 1 s hs
    have eq:(Scales.h L^beta q+(eta q L n)^2/τ)*t s=w*(te/τ+s):=by
      dsimp only [w,ReferenceBox.width,t,time,τ]
      field_simp [(tau_pos q L n).ne']
    have age0:=add_nonneg (div_nonneg he.1 hτ.le) hs.1
    refine ⟨hcol.2.2.1.trans ?_,hcol.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hw)⟩
    rw [mul_assoc,eq,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hw) age0
  · intro s hs
    change weight (nativeRate h n te) s*|(p 1 s).2.1-(p 0 s).2.1|≤_
    rw [htag 1 s hs,htag 0 s hs]
    exact upper s hs

end EulerLean.Patch.BootstrapMeasuredWeightPrice
