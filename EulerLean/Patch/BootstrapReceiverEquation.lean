import EulerLean.Patch.BootstrapComparisonRateFloor
import EulerLean.Patch.BootstrapOutgoingPairReference
import EulerLean.Patch.MaterialReceiverExpandingEquation

/-! The signed receiver equation on a native stopped interval, using the
measured entry line, quiet phase and outgoing direction of its donor. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapReceiverEquation
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open HierarchyQuietSelectedLowerCoordinateC1 BootstrapRegimeComparison BootstrapOutgoingPairReference
open SourceNormalizationJetsC1 BootstrapChartMaterial HierarchySourceCurrentWeightedDefectC1
open HierarchyQuietSelectedCommonProjectionsC1 SelectedFineTriangularComparisonHelper
open scoped ENNReal Topology

def physical {q L : ℝ} {N : ℕ} {hq : 1<q} (h : Pair q L N hq) (n : ℕ) (te s : ℝ) : ℝ :=
  MaterialCombinedGeometricStop.physicalDifference q L n (tags h) (time te (tau q L n) s)

def Equation {q L : ℝ} {N : ℕ} {hq : 1<q} (h : Pair q L N hq) (r : Reference)
    (n : ℕ) (te S θ : ℝ) (Φ : Phases n) : Prop :=
  let τ := tau q L n
  let μ := canonicalTags h
  let Ω := fun mode=>(h.evolution mode).vorticity
  let φ := Φ (Fin.last n)
  let u := normalizedShift r
  let ψ := MaterialReceiverSectionPhase.relative (μ 1) n te θ (φ 0)
  let f := ReceiverCoefficient.actualForcing u (timeRatio q L n) ψ
  let Rcmp := MaterialReceiverExpandingEquation.comparison q L te n Ω μ φ
  let Ri := ActualReceiverInnerForcing.inner q L te N n μ φ u θ (φ 0)
  let R := fun s=>Rcmp s+Ri s
  let Δ := physical h n te
  let rate := nativeRate h n te
  AbsolutelyContinuousOnInterval Δ 0 S ∧ ContinuousOn rate (Icc (0:ℝ) S) ∧
    IntegrableOn f (Icc 0 S) ∧ IntegrableOn R (Icc 0 S) ∧
    (∀s∈Icc (0:ℝ) S, ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioo 0 s)),
      HasDerivAt Δ (rate v*Δ v+epsilon q L n*f v+R v) v) ∧
    ∀s∈Ioo (0:ℝ) S, HasDerivAt Δ (rate s*Δ s+epsilon q L n*f s+R s) s ∧
      FineTriangularData q L (time te τ S) (time te τ s) te s n N Ω μ Φ

theorem on_prefix {q L H te S : ℝ} {N n : ℕ} {hq : 1<q} {h : Pair q L N hq}
    {C : BootstrapRegimeGeometry.Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference}
    (hg : Regime C B r h H) (hL : Real.log 8≤L) (hscale : Real.log 2≤3*alpha q*L)
    (hK : 16≤C.Kout) (hU : 2*C.hStar≤1/16) (hδ : C.δstar≤1/16)
    (hte : 0≤te) (hS : 0≤S) (hend : time te (tau q L n) S≤H)
    (hc : inStage q L N n H C.hStar C.Rout (tags h) 1 .chart (time te (tau q L n) S))
    {Φ : Phases n} (hΦ : PhaseData h n Φ (time te (tau q L n) S)) (θ : ℝ) :
    Equation h r n te S θ Φ := by
  let τ := tau q L n
  let T := time te τ S
  let μ := canonicalTags h
  let Ω := fun mode=>(h.evolution mode).vorticity
  let φ := Φ (Fin.last n)
  let u := normalizedShift r
  let f := ReceiverCoefficient.actualForcing u (timeRatio q L n) (MaterialReceiverSectionPhase.relative (μ 1) n te θ (φ 0))
  let R := fun s=>MaterialReceiverExpandingEquation.comparison q L te n Ω μ φ s+
    ActualReceiverInnerForcing.inner q L te N n μ φ u θ (φ 0) s
  let Δ := physical h n te
  let rate := nativeRate h n te
  let Δp := MaterialReceiverExpandingEquation.difference q L te n μ φ
  let P := fun mode s=>actualParameters q L (μ mode) n (φ mode) (time te τ s)
  have hτ : 0<τ := tau_pos q L n
  have hT : 0≤T := add_nonneg hte (mul_nonneg hτ.le hS)
  have hn := (hc.resolve_left (by decide)).1
  have geo := hg.2.2.choose_spec.2.1
  have ht {s : ℝ} (hs : s∈Icc (0:ℝ) S) : time te τ s ∈ Icc (0:ℝ) T :=
    ⟨add_nonneg hte (mul_nonneg hτ.le hs.1),add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)⟩
  obtain ⟨hrows,hclosed,hjets⟩ := BootstrapNativeParameterJets.on_chart hg hL hscale hU hδ ⟨hT,hend⟩ hc hΦ
  have hparam (mode : Fin 2) (s : ℝ) (hs : s∈Icc (0:ℝ) S) :
      (P mode s).1=ActualReceiverShapeBounds.state q L n (μ mode) (time te τ s) :=
    QuietReceiverRigidChart.parameters_shape _ ⟨P mode s,(hrows (Fin.last n) _ (ht hs) mode).2⟩
  have heq : EqOn Δ Δp (Icc (0:ℝ) S) := by
    intro s hs
    let t := time te τ s
    have htH : t∈Icc (0:ℝ) H := ⟨(ht hs).1,(ht hs).2.trans hend⟩
    have hmode (mode : Fin 2) : unstable q L n (tags h mode) t = (P mode s).1.2.1 := by
      have hh := ((geo.2.2 mode n hn.le t htH).2.2.2.2.1
        (BootstrapCoarserCharts.charts_on_prefix hc le_rfl (ht hs).2 mode)).1
      change _=(actualParameters q L (canonicalTags h mode) n (φ mode) t).1.2.1
      rw [BootstrapCoarserParameterFlow.parameters_eq h hg.1 ⟨htH.1,htH.2.trans geo.1.2⟩]
      exact hh.2.1
    exact congrArg₂ (·-·) (hmode 1) (hmode 0)
  have hACp := MaterialReceiverExpandingEquation.difference_ac hT hte hS (le_rfl : T≤T) hclosed
  have hAC : AbsolutelyContinuousOnInterval Δ 0 S := TransportMoment.absolutelyContinuousOnInterval_congr hACp
    (fun s hs=>(heq (by simpa only [uIcc_of_le hS] using hs)).symm)
  have hP (mode : Fin 2) : ContinuousOn (P mode) (Icc (0:ℝ) S) := ((hclosed (Fin.last n)).1 mode).2.comp
    (show ContinuousOn (time te τ) _ by unfold time; fun_prop) (fun _ hs=>ht hs)
  have hshape := (hP 1).fst.prodMk (hP 0).fst
  have hmap : MapsTo (fun s=>((P 1 s).1,(P 0 s).1)) (Icc (0:ℝ) S) (smallSaddleBox ×ˢ smallSaddleBox) :=
    fun _ hs=>⟨(hrows (Fin.last n) _ (ht hs) 1).2.1,(hrows (Fin.last n) _ (ht hs) 0).2.1⟩
  have hRate : ContinuousOn rate (Icc (0:ℝ) S) :=
    (SourceSaddleRateDifference.continuousOn_effectiveRate.comp hshape hmap).congr (fun s hs=>by
      change rate s=SourceSaddleRateDifference.effectiveRate (P 1 s).1 (P 0 s).1
      rw [hparam 1 s hs,hparam 0 s hs];rfl)
  have horbit := normalized_shift hg.2.1 hK
  have hF : ContinuousOn f (Icc (0:ℝ) S) := (ReceiverCoefficient.continuousOn_actualForcing horbit.1
    (timeRatio_pos q L n) (fun v hv=>(horbit.2.1 v hv).2) _).mono (fun _ hs=>hs.1)
  have hj {s : ℝ} (hs : s∈Ioo (0:ℝ) S) : HasDerivAt Δ (rate s*Δ s+epsilon q L n*f s+R s) s := by
    have hh := MaterialReceiverExpandingEquation.equation_at (N:=N) (θ:=θ) hn.le hte (le_rfl:T≤T)
      (hrows (Fin.last n)) hjets u (φ 0) hs
    rw [heq (Ioo_subset_Icc_self hs)]
    exact hh.congr_of_eventuallyEq (by filter_upwards [Ioo_mem_nhds hs.1 hs.2] with z hz;exact heq (Ioo_subset_Icc_self hz))
  have hD := (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp hAC.intervalIntegrable_deriv
  have hsum := (hRate.mul (hAC.continuousOn.mono Icc_subset_uIcc)).add (hF.const_mul (epsilon q L n))
  have hR : R=ᵐ[(volume : Measure ℝ).restrict (Icc 0 S)] fun s=>deriv Δ s-(rate s*Δ s+epsilon q L n*f s) := by
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioo] with s hs
    rw [(hj hs).deriv,add_sub_cancel_left]
  refine ⟨hAC,hRate,hF.integrableOn_compact isCompact_Icc,(hD.sub (hsum.integrableOn_compact isCompact_Icc)).congr hR.symm,?_,?_⟩
  · intro s hs
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioo] with v hv
    exact hj ⟨hv.1,hv.2.trans_le hs.2⟩
  · intro s hs
    have htI : time te τ s∈Ioo (0:ℝ) T :=
      ⟨add_pos_of_nonneg_of_pos hte (mul_pos hτ hs.1),add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hs.2 hτ)⟩
    exact ⟨hj hs,(fine_triangular_comparison_at hn.le Ω μ Φ hjets htI rfl
      (fun mode=>(hrows (Fin.last n) _ (ht (Ioo_subset_Icc_self hs)) mode).2)).2⟩

end EulerLean.Patch.BootstrapReceiverEquation
