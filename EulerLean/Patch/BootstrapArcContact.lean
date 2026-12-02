import EulerLean.Patch.BootstrapCompactArcOffset
import EulerLean.Patch.BootstrapArcParametersAll
import EulerLean.Patch.BootstrapStageNeighborhood
import EulerLean.Patch.BootstrapSectionRestriction

/-! The transverse outgoing section bounds the remaining compact-arc
time before its provisional deadline. These bounds and the signed
offset continue on the actual Euler histories through a possible first stop. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapArcContact
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry
open Definition41 BootstrapSectionTimes BootstrapStageNeighborhood BootstrapArcParametersAll
open BootstrapSectionRestriction HierarchySourceCurrentWeightedDefectC1
open scoped Topology
variable {q L:ℝ} {N n:ℕ} {hq:1<q} {C:Constants} {B:BootstrapRegimeComparison.Constants}
variable {r:Reference} {h:Pair q L N hq}

theorem before_deadline {H t ts w ε:ℝ} (reg:Regime C B r h H) (out:ArcOnRegime C r h H w ε)
    (ht:t∈Icc (0:ℝ) H) (stage:inStage q L N n H C.hStar C.Rout (tags h) 1 .arc t)
    (hit:positive q L N n H C.hStar C.Rout (tags h)=some ts):
    (t-ts)/tau q L n<r.Ta+w:=by
  by_contra! late
  have endTime:ts+tau q L n*(r.Ta+w)≤t:=by
    have hle:=(le_div_iff₀ (tau_pos q L n)).mp late
    linarith only [hle, mul_comm (tau q L n) (r.Ta+w)]
  obtain ⟨tout,htout,hout,_⟩:=
    (out.2 n stage.2.1 ts hit _ reg.2.2.choose_spec.1).2 (endTime.trans ht.2)
  exact (htout.2.trans_le endTime).not_ge (stage.2.2.2 tout hout)

/-- The open right margin for an arc entered at any strictly earlier
physical time. A simultaneous new section at another level is allowed. -/
theorem eventually_from_left {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (hu:2*C.hStar≤1/16)
    (hd:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout):
    ∀ᶠL:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H ts w ε:ℝ},
      H∈Ioc (0:ℝ) 1 → r.Ta+w<C.Tplus → BootstrapDonorImpulse.InitiallyZero h →
      ts<H → positive q L N n H C.hStar C.Rout (tags h)=some ts →
      inStage q L N n H C.hStar C.Rout (tags h) 1 .arc H →
      (∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ ArcOnRegime C r h t w ε) →
      ∀ᶠt in 𝓝[Icc (0:ℝ) 1] H,ArcBounds C h r.orbit n ts t ∧
        Metric.infDist (centered h 1 n t) (SourceArcSetGeometry.arcSet C.Tplus r.config)<C.δarc ∧
        (t-ts)/tau q L n<C.Tplus ∧
        ‖offset q L n (tags h 1) t‖<2*C.Cχ*(Scales.h L)^(beta q+1)*(R L n)^(5*alpha q):=by
  filter_upwards [BootstrapCompactArcOffset.eventually_on_arc h3 hr B hB hu hd ha hk] with L offsetBound
  intro N n hq h H ts w ε hH hEnd zero hts hit stage before
  let E:=SourceArcSetGeometry.arcSet C.Tplus r.config
  let a:=C.Cχ*(Scales.h L)^(beta q+1)*(R L n)^(5*alpha q)
  have hUnit:H∈Icc (0:ℝ) 1:=⟨hH.1.le,hH.2⟩
  have ts0:0≤ts:=((section_mem (q:=q) (L:=L) (hStar:=C.hStar) (Rout:=C.Rout) hH.1.le
    (tags h) (N-n)).1 ts (by simpa only [positive,if_pos stage.2.1.le] using hit)).1
  have beforeArc (t:ℝ) (ht:t∈Ico ts H):Metric.infDist (centered h 1 n t) E≤C.δarc/2 ∧
      (t-ts)/tau q L n≤r.Ta+w ∧ ‖offset q L n (tags h 1) t‖≤a:=by
    have t0:=ts0.trans ht.1
    obtain ⟨reg,out⟩:=before t ⟨t0,ht.2⟩
    have oldHit:positive q L N n t C.hStar C.Rout (tags h)=some ts:=
      (positive_prefix h h3 t0 hUnit ht.2.le).trans (clip_some.mpr ⟨hit,ht.1⟩)
    have oldStage:inStage q L N n t C.hStar C.Rout (tags h) 1 .arc t:=
      (inStage_prefix h h3 t0 hUnit ht.2.le 1 .arc le_rfl).mpr
        ⟨rfl,stage.2.1,⟨ts,ht.1,hit⟩,fun to_ ho=>ht.2.le.trans (stage.2.2.2 to_ ho)⟩
    obtain ⟨_,_,_,_,_,dist,_⟩:=out.1 t ⟨t0,le_rfl⟩ n oldStage
    exact ⟨dist.le,(before_deadline reg out ⟨t0,le_rfl⟩ oldStage oldHit).le,
      offsetBound reg zero ⟨t0,le_rfl⟩ oldStage⟩
  have sub:Ico ts H⊆Icc (0:ℝ) 1:=fun t ht=>⟨ts0.trans ht.1,ht.2.le.trans hH.2⟩
  have cl:H∈closure (Ico ts H):=by rw [closure_Ico hts.ne];exact ⟨hts.le,le_rfl⟩
  have pass (f:ℝ→ℝ) (c:ℝ) (hc:ContinuousOn f (Icc (0:ℝ) 1)) (hb:∀t∈Ico ts H,f t≤c):f H≤c:=
    ContinuousWithinAt.closure_le cl ((hc H hUnit).mono sub) continuousWithinAt_const hb
  have cd:=(Metric.continuous_infDist_pt E).comp_continuousOn (centered_continuous h h3 1 n)
  have ct:Continuous (fun t:ℝ=>(t-ts)/tau q L n):=by fun_prop
  have cx:=(BootstrapFiniteSections.axes_continuous h h3 1 n).snd.norm
  obtain ⟨_,_,_,_,_,hδ,_,_,_,_,_,_,_,hχ,_⟩:=hr.1
  have ap:0<a:=mul_pos (mul_pos hχ (Real.rpow_pos_of_pos (h_pos L) _)) (Real.rpow_pos_of_pos (R_pos L n) _)
  have dH:=pass _ _ cd (fun t ht=>(beforeArc t ht).1)
  have tH:=pass _ _ ct.continuousOn (fun t ht=>(beforeArc t ht).2.1)
  have xH:=pass _ a cx (fun t ht=>(beforeArc t ht).2.2)
  filter_upwards [(cd H hUnit).eventually_lt continuousWithinAt_const (dH.trans_lt (half_lt_self hδ)),
    ct.continuousWithinAt.eventually_lt continuousWithinAt_const (tH.trans_lt hEnd),
    (cx H hUnit).eventually_lt continuousWithinAt_const (xH.trans_lt (by linarith only [ap]:a<2*a)),
    (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hts) : Ici ts∈𝓝[Icc (0:ℝ) 1] H)] with t dist clock off later
  have off':‖offset q L n (tags h 1) t‖<2*C.Cχ*(Scales.h L)^(beta q+1)*(R L n)^(5*alpha q):=by
    simpa only [offset,a,mul_assoc] using off
  exact ⟨⟨dist.le.trans (by linarith only [hδ]),⟨div_nonneg (sub_nonneg.mpr later) (tau_pos q L n).le,clock.le⟩,
    off'.le⟩,dist,clock,off'⟩

end EulerLean.Patch.BootstrapArcContact
