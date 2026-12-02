import EulerLean.Patch.BootstrapNewPositiveState
import EulerLean.Patch.BootstrapArcContact

/-! The entire compact arc guard on the closed endpoint and to its
right, including the instant of a newly reached positive section. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapArcAtAnyContact
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry Definition41
open BootstrapSectionTimes BootstrapChartAllowanceUniform BootstrapArcParametersAll BootstrapStageNeighborhood
open HierarchySourceCurrentWeightedDefectC1
open scoped Topology

theorem eventually_near {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (hu:2*C.hStar≤1/16)
    (hd:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout):
    ∀ᶠL:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H ts Ccap w ε:ℝ},H∈Ioc (0:ℝ) 1 →
      r.Ta+w<C.Tplus → BootstrapDonorImpulse.InitiallyZero h →
      positive q L N n H C.hStar C.Rout (tags h)=some ts →
      inStage q L N n H C.hStar C.Rout (tags h) 1 .arc H →
      (∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ Outputs C B h t Ccap ∧ ArcOnRegime C r h t w ε) →
      ∀ᶠt in 𝓝[Icc (0:ℝ) 1] H,H≤t → ArcBounds C h r.orbit n ts t:=by
  obtain ⟨_,_,_,_,_,hδ,_,hT,_,_,_,_,_,hχ,_⟩:=hr.1
  filter_upwards [BootstrapNewPositiveState.eventually_at_hit h3 hr B hu hd hδ,
    BootstrapArcContact.eventually_from_left h3 hr B hB hu hd ha hk] with L initial closed
  intro N n hq h H ts Ccap w ε hH finish zero hit stage before
  obtain ⟨u,hle,hu'⟩:=stage.2.2.1
  have ht:ts≤H:=(Option.some.inj (hit.symm.trans hu')).trans_le hle
  rcases ht.lt_or_eq with past | equal
  · exact (closed hH finish zero past hit stage (fun t ht=>⟨(before t ht).1,(before t ht).2.2⟩)).mono
      (fun t hrow _=>hrow.1)
  subst ts
  have init:=initial hH stage.2.1 hit (fun t ht=>⟨(before t ht).1,(before t ht).2.1⟩)
  let a:=C.Cχ*(Scales.h L)^(beta q+1)*(R L n)^(5*alpha q)
  have ap:0<a:=mul_pos (mul_pos hχ (Real.rpow_pos_of_pos (h_pos L) _)) (Real.rpow_pos_of_pos (R_pos L n) _)
  have unit:H∈Icc (0:ℝ) 1:=⟨hH.1.le,hH.2⟩
  have distC:=(Metric.continuous_infDist_pt (SourceArcSetGeometry.arcSet C.Tplus r.config)).comp_continuousOn (centered_continuous h h3 1 n)
  have timeC:Continuous (fun t:ℝ=>(t-H)/tau q L n):=by fun_prop
  have oldX:‖offset q L n (tags h 1) H‖<2*a:=init.2.2.trans_lt (by linarith only [ap])
  filter_upwards [(distC H unit).eventually_lt continuousWithinAt_const init.2.1,
    timeC.continuousWithinAt.eventually_lt continuousWithinAt_const (by simpa using hT),
    ((BootstrapFiniteSections.axes_continuous h h3 1 n).snd.norm H unit).eventually_lt continuousWithinAt_const oldX]
    with t dist clock x
  intro later
  have x':‖offset q L n (tags h 1) t‖<2*C.Cχ*(Scales.h L)^(beta q+1)*(R L n)^(5*alpha q):=by
    simpa only [offset,a,mul_assoc] using x
  exact ⟨dist.le.trans (by linarith only [hδ]),⟨div_nonneg (sub_nonneg.mpr later) (tau_pos q L n).le,clock.le⟩,x'.le⟩

end EulerLean.Patch.BootstrapArcAtAnyContact
