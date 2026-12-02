import EulerLean.Patch.BootstrapNewPositiveState
import EulerLean.Patch.BootstrapArcContact
import EulerLean.Patch.BootstrapOutgoingEntryLocalization

/-! The ordinary positive and outgoing sections remain distinct at a
first stop. At the outgoing root the original compact-arc comparison
localizes the four actual centroids in the same measured rotation. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapNewOutgoingState
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField BootstrapFinitePair BootstrapRegimeGeometry
open Definition41 BootstrapSectionTimes BootstrapSectionRestriction BootstrapChartAllowanceUniform
open BootstrapArcParametersAll BootstrapOutgoingEntryLocalization SourceSectionRadius RotationNormalization
open BootstrapArcCentroidJets SourceNormalizationJetsC1
open scoped Topology

theorem eventually_distinct {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hu:2*C.hStar≤1/16) (hd:C.δstar≤1/16):
    ∀ᶠL:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H Ccap:ℝ},
      H∈Ioc (0:ℝ) 1 → n<N →
      (∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ Outputs C B h t Ccap) →
      positive q L N n H C.hStar C.Rout (tags h)=some H →
      outgoing q L N n H C.hStar C.Rout (tags h)≠some H:=by
  obtain ⟨cont,mono⟩:=BootstrapArcDeadline.reference_window hr
  have hTa:=hr.2.2.1
  have hT:=hr.2.2.2.1
  obtain ⟨ξ,hξ,localize⟩:=existing_root hTa hT cont mono hr.2.2.2.2.2.2.2.1 (half_pos hTa)
  filter_upwards [BootstrapNewPositiveState.eventually_at_hit h3 hr B hu hd hξ] with L start
  intro N n hq h H Ccap hH hn old hp ho
  obtain ⟨θ,_,close⟩:=(start hH hn hp old).1
  have unit:H∈Icc (0:ℝ) 1:=⟨hH.1.le,hH.2⟩
  have rr:radius (centered h 1 n H)=C.Rout:=(BootstrapArcDeadline.centered_radius h h3 n unit).trans
    (((BootstrapFiniteSections.outgoing_iff h h3 unit hn hp).mp ho).2.1)
  have impossible:=(localize (Circle.exp θ) (s:=0) ⟨le_rfl,(hTa.trans hT).le⟩ _ close rr).1
  rw [zero_sub,abs_neg,abs_of_pos hTa] at impossible
  linarith only [impossible,hTa]

/-- Every time-dependent estimate is supplied at a strictly earlier
physical prefix. The fixed turn is measured at the positive section. -/
theorem localize {C:Constants} {r:Reference} (hr:r.valid C) {ζ:ℝ} (hζ:0<ζ):
    ∃δ>0,∀{q L:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {B:BootstrapRegimeComparison.Constants}
      {H ts w ε:ℝ} {Q:Circle},3≤q → H∈Ioc (0:ℝ) 1 → n<N → ts<H → ε≤δ →
      positive q L N n H C.hStar C.Rout (tags h)=some ts → outgoing q L N n H C.hStar C.Rout (tags h)=some H →
      (∀t∈Ico ts H,Regime C B r h t ∧ ArcOnRegime C r h t w ε ∧ ∃e:ℕ→Circle,Matched C r h t e ∧ e n=Q) →
      |(H-ts)/tau q L n-r.Ta|<ζ ∧ ‖centered h 1 n H-rotateConfiguration Q (r.config r.Ta)‖<ζ:=by
  obtain ⟨cont,mono⟩:=BootstrapArcDeadline.reference_window hr
  obtain ⟨ξ,hξ,localize⟩:=existing_root hr.2.2.1 hr.2.2.2.1 cont mono hr.2.2.2.2.2.2.2.1 hζ
  refine ⟨ξ/2,half_pos hξ,?_⟩
  intro q L N n hq h B H ts w ε Q h3 hH hn ltH accuracy hp ho earlier
  let clock:=fun t:ℝ=>(t-ts)/tau q L n
  have τ:=tau_pos q L n
  have unit:H∈Icc (0:ℝ) 1:=⟨hH.1.le,hH.2⟩
  have t0:0≤ts:=((section_mem (q:=q) (L:=L) (hStar:=C.hStar) (Rout:=C.Rout) hH.1.le
    (tags h) (N-n)).1 ts (by simpa only [positive,if_pos hn.le] using hp)).1
  have cl:H∈closure (Ico ts H):=by rw [closure_Ico ltH.ne];exact ⟨ltH.le,le_rfl⟩
  have past (t:ℝ) (ht:t∈Ico ts H):clock t∈Icc (0:ℝ) C.Tplus ∧
      ‖centered h 1 n t-rotateConfiguration Q (r.config (clock t))‖≤ε:=by
    obtain ⟨reg,arc,e,hm,hQ⟩:=earlier t ht
    have nz:=t0.trans ht.1
    have oldHit:positive q L N n t C.hStar C.Rout (tags h)=some ts:=
      (positive_prefix h h3 nz unit ht.2.le).trans (clip_some.mpr ⟨hp,ht.1⟩)
    have stage:inStage q L N n t C.hStar C.Rout (tags h) 1 .arc t:=
      (inStage_prefix h h3 nz unit ht.2.le 1 .arc le_rfl).mpr
        ⟨rfl,hn,⟨ts,ht.1,hp⟩,fun u hou=>(Option.some.inj (ho.symm.trans hou)) ▸ ht.2.le⟩
    have age:=((reg.2.2.choose_spec.2.1.2.2 1 n hn.le t ⟨nz,le_rfl⟩).2.2.2.2.2.1 stage ts oldHit).2.1
    have inv:time ts (tau q L n) (clock t)=t:=by dsimp only [time,clock];rw [mul_div_cancel₀ _ τ.ne'];ring
    have bound:=((arc.2 n hn ts oldHit e hm).1 (clock t) age inv.le (clock t) ⟨age.1,le_rfl⟩).1
    simpa only [state,inv,hQ] using And.intro age bound.le
  have cc:Continuous clock:=by dsimp only [clock];fun_prop
  have ageH:clock H∈Icc (0:ℝ) C.Tplus:=⟨div_nonneg (sub_nonneg.mpr ltH.le) τ.le,
    ContinuousWithinAt.closure_le cl cc.continuousWithinAt continuousWithinAt_const (fun t ht=>(past t ht).1.2)⟩
  have cm:MapsTo clock (Icc ts H) (Icc (0:ℝ) C.Tplus):=fun t ht=>
    ⟨div_nonneg (sub_nonneg.mpr ht.1) τ.le,((div_le_div_iff_of_pos_right τ).mpr (sub_le_sub_right ht.2 ts)).trans ageH.2⟩
  have rotated:Continuous (rotateConfiguration Q):=continuous_pi fun i=>(rotation Q).continuous.comp (continuous_apply i)
  have bound:=ContinuousWithinAt.closure_le cl
    (((BootstrapStageNeighborhood.centered_continuous h h3 1 n).mono (Icc_subset_Icc t0 hH.2)).sub
      (rotated.comp_continuousOn (cont.comp cc.continuousOn cm)) |>.norm H ⟨ltH.le,le_rfl⟩ |>.mono Ico_subset_Icc_self)
    continuousWithinAt_const (fun t ht=>(past t ht).2)
  have rr:radius (centered h 1 n H)=C.Rout:=(BootstrapArcDeadline.centered_radius h h3 n unit).trans
    (((BootstrapFiniteSections.outgoing_iff h h3 unit hn hp).mp ho).2.1)
  exact localize Q ageH _ (bound.trans_lt (accuracy.trans_lt (half_lt_self hξ))) rr

end EulerLean.Patch.BootstrapNewOutgoingState
