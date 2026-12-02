import EulerLean.Patch.ReceiverProjectionLedger
import EulerLean.Patch.BootstrapOriginalAdjacentLine
import EulerLean.Patch.BootstrapQuietRigidTrack
import EulerLean.Patch.BootstrapMeasuredChartPaths
import EulerLean.Patch.BootstrapNormalizedSourceData
import EulerLean.Patch.MovingReceiverProjection

/-! The moving tensor and the normalized source forcing use the same physical line
and the same quiet phase at the actual donor section, as in (5.20)–(5.22). -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapMeasuredProjectionPrice
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapOutgoingPairReference BootstrapRegimeComparison BootstrapChartMaterial SourceNormalizationJetsC1
open CurrentWeightedDifferenceIntegral WeightedPhysicalGradientTails ReceiverCoefficient
open HierarchyQuietSelectedLowerCoordinateC1 ReceiverFineWeightedIntegral

theorem eventually_on_prefix {q:ℝ} (h3:3≤q) {C:BootstrapRegimeGeometry.Constants} {r:Reference} (hr:r.valid C)
    (hK:16≤C.Kout) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) :
    ∃d>(0:ℝ),d≤1 ∧ ∃J≥(0:ℝ),
    ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te S:ℝ} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → n<N → BootstrapOriginalAdjacentLine.InitialGap h n →
      outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0<S → let T:=time te (tau q L n) S
      T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T → At C B h n Φ G te T →
      ∀θ:ℝ,let μ:=canonicalTags h 1
        let φ:=Φ (Fin.last n)
        let p:=fun s=>actualParameters q L μ n (φ 1) (time te (tau q L n) s)
        let sig:=MovingReceiverProjection.signal q L te n μ (normalizedShift r) θ p
        let f:=actualForcing (normalizedShift r) (timeRatio q L n) (MaterialReceiverSectionPhase.relative μ n te θ (φ 0))
        ContinuousOn sig (Icc (0:ℝ) S) ∧ Weighted (nativeRate h n te) (fun s=>|sig s-f s|) S
          (J*((D q L n)^(-d)+timeRatio q L n+tau q L n*Scales.h L^beta q+positionRatio q L n)) := by
  obtain ⟨Rq,hRq,htrack⟩:=BootstrapQuietRigidTrack.eventually_track h3 hr hu hδ ha hk
  obtain ⟨M,hM,hpaths⟩:=BootstrapMeasuredChartPaths.eventually_paths h3 C hr.1 hu hδ
  obtain ⟨C₀,hC₀,hSource⟩:=BootstrapNormalizedSourceData.exists_bound hK (normalized_shift hr hK)
  let c:=(8*M)⁻¹
  have hc:0<c:=inv_pos.mpr (by positivity)
  have hMc:M*c≤1/4:=by dsimp only [c];rw [mul_inv_rev,←mul_assoc,mul_inv_cancel₀ hM.ne',one_mul];norm_num
  have hCs:=add_nonneg hB.2.2.2.2.2.2.2.2.2.1.le hr.1.2.2.2.2.2.2.2.1.le
  obtain ⟨d,hd,hd1,J,hJ,hproj⟩:=ReceiverProjectionLedger.on_schedule lambda_pos h3
    (show 0<2*C.cstar from mul_pos (by norm_num) hr.1.2.2.2.2.1) hC₀.le hCs hM.le hc hMc
    (BootstrapMeasuredChartPaths.coefficient_nonneg hB) hRq.le (normalizedShift r) (normalized_shift hr hK).1 hSource
  refine ⟨d,hd,hd1,J,hJ,?_⟩
  filter_upwards [hproj,htrack,hpaths,eventually_scale_admissible h3,
    ConcentricMarginParameters.eventually_margin hr.1.1 (1/2)] with L proj track paths hl hMargin
  intro N n hq h H te S Φ G hg hzero hn hgap hd hS
  dsimp only
  intro hend hchart hat θ
  let τ:=tau q L n
  let T:=time te τ S
  let p:=fun b s=>actualParameters q L (canonicalTags h b) n (Φ (Fin.last n) b) (time te τ s)
  have he:=BootstrapOutgoingPairGeometry.entry_mem hg (Nat.succ_le_of_lt hn) hd
  have hH:0<H:=(add_pos_of_nonneg_of_pos he.1 (mul_pos (tau_pos q L n) hS)).trans_le hend
  have hl0:=BootstrapOriginalAdjacentLine.on_prefix hg hH hl.1 hl.2 (by linarith only [hMargin])
    ha hk hn hgap he.1 hS.le hend
  have hsched:te≤(B.Csched+C.Tplus)*(∑j∈Finset.Icc (n+1) N,tau q L j*(1+ell q L j)):=by
    have hh:=BootstrapChartClock.capped_outgoing_le hg hl.1 (Nat.succ_le_of_lt hn)
    rw [BootstrapChartClock.cappedOutgoing,hd] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (OriginalSectionSchedule.le_inclusive h3 hl.1 (n+1) N) hCs)
  obtain ⟨hp,hi,hrate,hdiff⟩:=paths hg hn he.1 hS.le hend hchart hat
  have hlow:∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lambda/2≤nativeRate h n te s:=
    (ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioo (a:=(0:ℝ)) (b:=S))).mono
      (fun s hs=>(hrate s (Ioo_subset_Icc_self hs)).1)
  exact proj he.1 hS.le hr.1.2.1.le hsched hl0 θ (Φ (Fin.last n) 0) (p 1) (p 0) (hp 1).1 (hp 1).2
    (track hg hzero hn he.1 hS hend hchart Φ hat.1) _ hi (fun s hs=>(hrate s hs).2) hlow
    (fun s hs=>hdiff s ⟨hs.1,hs.2.trans (min_le_right _ _)⟩)

end EulerLean.Patch.BootstrapMeasuredProjectionPrice
