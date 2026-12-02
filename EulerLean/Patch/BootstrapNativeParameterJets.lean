import EulerLean.Patch.BootstrapRetainedParameters

/-! The comparison's original phase functions, from physical zero through
the present stopped endpoint, carry the differential of every material chart
coordinate. This includes coarser indices on the fine observer's clock. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapNativeParameterJets
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapRegimeComparison HierarchySourceCurrentWeightedDefectC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCommonLowerJetsC1
open SourceNormalizationJetsC1 BootstrapCoarserParameterFlow BootstrapRetainedParameters
open scoped ENNReal Topology

private theorem ac_zero {E : Type*} [PseudoMetricSpace E] (f : ℝ→E) :
    AbsolutelyContinuousOnInterval f 0 0 := by
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ=>f 0) 0 0 :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  exact TransportMoment.absolutelyContinuousOnInterval_congr hconst (by
    intro t ht
    have he : t=0 := by simpa only [uIcc_self,Icc_self,mem_singleton_iff] using ht
    rw [he])

theorem on_chart {q L H T : ℝ} {N n : ℕ} {hq : 1<q} {h : Pair q L N hq}
    {C : BootstrapRegimeGeometry.Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference}
    (hg : Regime C B r h H) (hL : Real.log 8≤L) (hscale : Real.log 2≤3*alpha q*L)
    (hU : 2*C.hStar≤1/16) (hδ : C.δstar≤1/16) (htime : T∈Icc (0:ℝ) H)
    (hc : inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T)
    {Φ : Phases n} (hΦ : PhaseData h n Φ T) :
    let μ := canonicalTags h
    let Ω := fun mode=>(h.evolution mode).vorticity
    (∀j : Fin (n+1), ActualReceiverCenteredPaths.ChartRows q L T j μ (Φ j)) ∧
    ClosedParameterData q L T n μ Φ ∧ ActualParameterJetsData q L T n N Ω μ Φ := by
  have geo := hg.2.2.choose_spec.2.1
  have ht1 {t : ℝ} (ht : t∈Icc (0:ℝ) T) : t∈Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans (htime.2.trans geo.1.2)⟩
  let μ := canonicalTags h
  let Ω := fun mode=>(h.evolution mode).vorticity
  have hr (j : Fin (n+1)) : ActualReceiverCenteredPaths.ChartRows q L T j μ (Φ j) := by
    intro t ht mode
    have hj : (j:ℕ)≤N := (Nat.le_of_lt_succ j.isLt).trans (hc.resolve_left (by decide)).1.le
    have hrow := BootstrapCoarserCharts.chart_rows hg hU hδ htime.2 hc hΦ j t ht mode
    have hP := parameters_eq h hg.1 (ht1 ht) mode j (Φ j mode)
    have hγ := BootstrapChartMaterial.canonical_axes h hg.1 mode j (ht1 ht)
    change _ ∧ (actualParameters q L (canonicalTags h mode) j (Φ j mode) t).1∈_ ∧ _ ∧ axes q L j (canonicalTags h mode) t=_
    rw [hP,hγ]
    refine ⟨?_,hrow.2⟩
    intro i
    have hf := on_unit h hg.1 mode
    have htop := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hf.1 (hf.2.2 j i).1
      ((disk_properties h mode j i).1 ⊤) t (ht1 ht)).1
    exact SourceProbabilityMoments.centroid (d_pos q L j) htop
      (BootstrapChartMaterial.macro_carrier hg mode ⟨ht.1,ht.2.trans htime.2⟩ hj i)
  refine ⟨hr,?_⟩
  have hjoint (j : Fin (n+1)) (mode : Fin 2) :
      AbsolutelyContinuousOnInterval (actualParameters q L (μ mode) j (Φ j mode)) 0 T ∧
      ∀t∈Ioo (0:ℝ) T, HierarchySourceFullParameterJetC1.OffsetQueryData q L 0 (t/tau q L j) j N (Ω mode) (μ mode) ∧
        ∀tin τobs s, time tin τobs s=t → HasDerivAt (fun u=>actualParameters q L (μ mode) j (Φ j mode) (time tin τobs u))
          ((τobs/tau q L j) • parameterVelocity q L N (Ω mode) (μ mode) j t) s := by
    rcases eq_or_lt_of_le htime.1 with he | hT
    · subst T
      exact ⟨ac_zero _,fun _ ht=>(ht.1.trans ht.2).false.elim⟩
    obtain ⟨_,_,_,_,hfull⟩ := full_on_prefix
    have hp := hfull hg hL hscale hU hδ hT htime.2 hc j mode
    have hb (t : ℝ) (ht : t∈Icc (0:ℝ) T) := (hr j t ht mode).2
    have hz : axes q L j (μ mode) 0=axes q L j (tags h mode) 0 :=
      BootstrapChartMaterial.canonical_axes h hg.1 mode j ⟨le_rfl,zero_le_one⟩
    exact retained_lift htime.1 hp (hΦ j mode).1 (by rw [hz]; exact (hΦ j mode).2.1)
      (fun t ht=>(hb t ht).2.2) (fun t ht=>⟨_,hb t ht⟩)
  constructor
  · intro j
    let P := fun mode=>actualParameters q L (μ mode) j (Φ j mode)
    have hP (mode : Fin 2) := (hjoint j mode).1
    have hD : AbsolutelyContinuousOnInterval (fun t=>P 1 t-P 0 t) 0 T := (hP 1).sub (hP 0)
    have hnorm := Euler.absolutelyContinuousOnInterval_comp_lipschitz hD
      (lipschitzWith_one_norm : LipschitzWith 1 (norm : FullChartSmooth.Parameters→ℝ))
    exact ⟨fun mode=>⟨hP mode,(hP mode).continuousOn.mono Icc_subset_uIcc⟩,hD,
      hD.continuousOn.mono Icc_subset_uIcc,hnorm,hnorm.continuousOn.mono Icc_subset_uIcc⟩
  intro j t ht
  refine ⟨fun mode=>((hjoint j mode).2 t ht).1,?_⟩
  intro tin s he
  let ratio := tau q L n/tau q L j
  let R := fun mode=>parameterVelocity q L N (Ω mode) (μ mode) j t
  let P := fun mode u=>actualParameters q L (μ mode) j (Φ j mode) (time tin (tau q L n) u)
  let D := fun u=>P 1 u-P 0 u
  have hjet (mode : Fin 2) : HasDerivAt (P mode) (ratio • R mode) s :=
    ((hjoint j mode).2 t ht).2 tin (tau q L n) s he
  have hd : HasDerivAt D (ratio • (R 1-R 0)) s := ((hjet 1).sub (hjet 0)).congr_deriv (smul_sub _ _ _).symm
  refine ⟨fun mode=>⟨hjet mode,(hjet mode).deriv⟩,hd,hd.deriv,?_⟩
  intro ε hε
  have hshift : HasDerivAt (fun l=>D (s+l)) (ratio • (R 1-R 0)) 0 := by
    have hh : HasDerivAt D (ratio • (R 1-R 0)) (s+id (0:ℝ)) := by simpa only [id_eq,add_zero] using hd
    simpa only [Function.comp_def,id_eq,add_zero,one_smul] using hh.scomp 0 ((hasDerivAt_id (0:ℝ)).const_add s)
  have hbound := hshift.hasDerivWithinAt.limsup_slope_norm_le (s:=Ioi (0:ℝ))
    (lt_add_of_pos_right ‖ratio • (R 1-R 0)‖ hε)
  filter_upwards [hbound,self_mem_nhdsWithin] with l hl hpos
  change 0<l at hpos
  change (‖D (s+l)‖-‖D s‖)/l<‖ratio • (R 1-R 0)‖+ε
  simpa only [sub_zero,add_zero,Real.norm_eq_abs,abs_of_pos hpos,div_eq_mul_inv,mul_comm] using hl

end EulerLean.Patch.BootstrapNativeParameterJets
