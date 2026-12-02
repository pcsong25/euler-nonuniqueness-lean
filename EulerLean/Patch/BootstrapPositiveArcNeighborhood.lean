import EulerLean.Patch.BootstrapStageNeighborhood
import EulerLean.Patch.BootstrapStaticCompatibility
import EulerLean.Patch.BootstrapDonorSections

/-! Right-hand geometric restart at the actual positive section in
Proposition 4.6. Bounds on the closed incoming interval yield the new
arc conditions on the original physical flow past its current horizon. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPositiveArcNeighborhood
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic BootstrapFinitePair
open BootstrapRegimeGeometry BootstrapSectionTimes Definition41 BootstrapStageNeighborhood
open HierarchySourceCurrentWeightedDefectC1 BootstrapStaticCompatibility
open scoped Topology

variable {q L:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
  {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference} {H ts:ℝ}

theorem at_positive (hg:Regime C B r h H) (hn:n<N)
    (hit:positive q L N n H C.hStar C.Rout (tags h)=some ts):
    ts∈Icc (0:ℝ) H ∧ inStage q L N n H C.hStar C.Rout (tags h) 1 .arc ts:=by
  obtain ⟨_,he,_,ht,_,_,_⟩:=BootstrapPositiveSection.donor hg hn hit
  refine ⟨⟨he.1.trans ht.1,ht.2⟩,rfl,hn,⟨ts,le_rfl,hit⟩,?_⟩
  intro tout hout
  obtain ⟨t,ht',hp,_⟩:=BootstrapDonorSections.predecessor hg hn hout
  exact (Option.some.inj (hit.symm.trans hp)).trans_le ht'.2

/-- Strict arc margins at and to the right of the attained hit. -/
theorem exists_right (hg:Regime C B r h H) (hL:0≤L) (hn:n<N)
    (hit:positive q L N n H C.hStar C.Rout (tags h)=some ts) (hEnd:ts<1)
    (arc:ArcOutput C r h H) (chart:BootstrapChartConcentration.Bounds C h ts n 1):
    ∃U∈Ioc ts (1:ℝ),∀t∈Icc ts U,
      Patches C h 1 n .arc ((C.cstar/32)*d q L n) t ∧
      ArcBounds C h r.orbit n ts t ∧
      Metric.infDist (centered h 1 n t) (SourceArcSetGeometry.arcSet C.Tplus r.config)<C.δarc ∧
      (t-ts)/tau q L n<C.Tplus ∧
      ‖offset q L n (tags h 1) t‖<2*C.Cχ*(Scales.h L)^(beta q+1)*(R L n)^(5*alpha q):=by
  obtain ⟨ht,hst⟩:=at_positive hg hn hit
  have ht1:ts∈Icc (0:ℝ) 1:=⟨ht.1,hEnd.le⟩
  obtain ⟨_,_,_,_,hp,hclose,_⟩:=arc ts ht n hst
  obtain ⟨_,_,_,_,hcs,ha,_,hTp,_,hCa,_,_,_,hχ,_⟩:=hg.2.1.1
  have hd:=d_pos q L n
  have hcore:(C.cstar/64)*d q L n≤(C.cstar/32)*d q L n:=
    mul_le_mul_of_nonneg_right (by linarith only [hcs]) hd.le
  have patches:=patches_near hg hL 1 hn.le ht .arc hCa (fun i=>⟨(hp i).1,
    (hp i).2.trans (Metric.ball_subset_ball hcore)⟩)
  let a:=C.Cχ*(Scales.h L)^(beta q+1)*(R L n)^(5*alpha q)
  have hapos:0<a:=mul_pos (mul_pos hχ (Real.rpow_pos_of_pos (h_pos L) _)) (Real.rpow_pos_of_pos (R_pos L n) _)
  have hoff:‖offset q L n (tags h 1) ts‖≤a:=by
    rw [BootstrapChartConcentration.offset_eq_midpoint h hg.1 1 n ht1,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hd.le),←div_eq_inv_mul]
    exact (chart.1 ts ⟨ht.1,le_rfl⟩).2.2.2.2.1
  have hdist:=((Metric.continuous_infDist_pt _).comp_continuousOn
    (centered_continuous h hg.1 1 n) ts ht1).eventually_lt continuousWithinAt_const
      (hclose.trans (half_lt_self ha))
  have ho:=((BootstrapFiniteSections.axes_continuous h hg.1 1 n).snd.norm ts ht1).eventually_lt
    continuousWithinAt_const (hoff.trans_lt (by linarith only [hapos] : a<2*a))
  have hclock:Continuous (fun t:ℝ=>(t-ts)/tau q L n):=by fun_prop
  have htime:∀ᶠt in 𝓝[Icc (0:ℝ) 1] ts,(t-ts)/tau q L n<C.Tplus:=
    (hclock.continuousWithinAt).eventually_lt continuousWithinAt_const (by simpa using hTp)
  obtain ⟨U,hU,good⟩:=right_interval ht.1 hEnd (patches.and (hdist.and (htime.and ho)))
  refine ⟨U,hU,?_⟩
  intro t htU
  obtain ⟨hP,hD,hT,hO⟩:=good t htU
  have hO':‖offset q L n (tags h 1) t‖<2*C.Cχ*(Scales.h L)^(beta q+1)*(R L n)^(5*alpha q):=by
    simpa only [offset,a,mul_assoc] using hO
  exact ⟨hP,⟨hD.le.trans (by linarith only [ha]),⟨div_nonneg (sub_nonneg.mpr htU.1) (tau_pos q L n).le,hT.le⟩,
    hO'.le⟩,hD,hT,hO'⟩

end EulerLean.Patch.BootstrapPositiveArcNeighborhood
