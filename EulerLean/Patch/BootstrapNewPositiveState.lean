import EulerLean.Patch.BootstrapChartInteriorContact
import EulerLean.Patch.BootstrapArcCoordinates
import EulerLean.Patch.BootstrapChartAllowanceUniform

/-! Initialize the compact arc at a first positive section which is
itself the limit of shorter regimes. Its rotation reconstructs the
physical axes at the new time and the signed difference fixes the exit
coordinate. This also covers the final physical endpoint. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapNewPositiveState
open Set Filter MeasureTheory Euler Vortex Scales FullChartSmooth BootstrapFinitePair BootstrapRegimeGeometry
open Definition41 BootstrapSectionTimes BootstrapPositiveSection BootstrapChartAllowanceUniform
open HierarchySourceCurrentWeightedDefectC1 SourceQuietChartClosure
open private estimates from EulerLean.Patch.BootstrapStrictChartCoordinates
open private monitors from EulerLean.Patch.BootstrapChartInteriorContact
open scoped Topology

theorem eventually_at_hit {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hu:2*C.hStar≤1/16) (hd:C.δstar≤1/16) {ζ:ℝ} (hζ:0<ζ):
    ∀ᶠL:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H Ccap:ℝ},
      H∈Ioc (0:ℝ) 1 → n<N → positive q L N n H C.hStar C.Rout (tags h)=some H →
      (∀s∈Ico (0:ℝ) H,Regime C B r h s ∧ Outputs C B h s Ccap) →
      let γ:=(axes q L n (tags h 1) H).1
      (∃θ:ℝ,γ=Reconstruction.fromSaddle (Intrinsic.A γ.1 γ.2) (ActualSaddle.U γ.1 γ.2)
        (ActualSaddle.V γ.1 γ.2) θ ∧
        ‖centered h 1 n H-RotationNormalization.rotateConfiguration (Circle.exp θ) (r.config 0)‖<ζ) ∧
      Metric.infDist (centered h 1 n H) (SourceArcSetGeometry.arcSet C.Tplus r.config)<ζ ∧
      ‖offset q L n (tags h 1) H‖≤C.Cχ*(Scales.h L)^(beta q+1)*(R L n)^(5*alpha q):=by
  obtain ⟨M,hM,matchDist⟩:=SourceEntryMatching.exists_matched_distance_bound
  let ε:=ζ/(2*M)
  have hε:0<ε:=div_pos hζ (mul_pos (by norm_num) hM)
  filter_upwards [eventually_error h3 C 1 hε] with L tiny
  intro N n hq h H Ccap hH hn hit before
  dsimp only
  have unit:H∈Icc (0:ℝ) 1:=⟨hH.1.le,hH.2⟩
  have sub:Ico (0:ℝ) H⊆Icc (0:ℝ) 1:=fun s hs=>⟨hs.1,hs.2.le.trans hH.2⟩
  have cl:H∈closure (Ico (0:ℝ) H):=by rw [closure_Ico hH.1.ne];exact ⟨hH.1.le,le_rfl⟩
  have pass (f:ℝ→ℝ) (c:ℝ) (hc:ContinuousOn f (Icc (0:ℝ) 1)) (hb:∀s∈Ico (0:ℝ) H,f s≤c):f H≤c:=
    ContinuousWithinAt.closure_le cl ((hc H unit).mono sub) continuousWithinAt_const hb
  have stage (s:ℝ) (hs:s∈Ico (0:ℝ) H):inStage q L N n s C.hStar C.Rout (tags h) 1 .chart s:=
    (BootstrapSectionRestriction.inStage_prefix h h3 hs.1 unit hs.2.le 1 .chart le_rfl).mpr
      (chart_before hn hit hs.2.le)
  let μ:=tags h 1
  let γ:=axes q L n μ H
  have box:γ∈sourceBox:=(at_contact hH.1 hH.2 _ (BootstrapFiniteSections.axes_continuous h h3 1 n)
    (fun s hs=>BootstrapChartMaterial.source_box_of_chart hu hd
      ((((before s hs).1.2.2.choose_spec.2.1.2.2 1 n hn.le s ⟨hs.1,le_rfl⟩).2.2.2.2.1 (stage s hs)).1))).1
  have old (s:ℝ) (hs:s∈Ico (0:ℝ) H):=estimates (before s hs).1 1 hn.le ⟨hs.1,le_rfl⟩ (stage s hs)
  have small (s:ℝ) (hs:s∈Ico (0:ℝ) H):error q L C n s≤ε:=(tiny n s (sub hs)).2.1.le
  obtain ⟨_,vcont,acont,xcont⟩:=monitors h h3 1 n
  have qcont:=(monitors h h3 0 n).1
  have hv:=pass _ ε vcont (fun s hs=>(old s hs).1.trans (small s hs))
  have ha:=pass _ ε acont (fun s hs=>(old s hs).2.1.trans (small s hs))
  have hx:=pass _ ε xcont (fun s hs=>(old s hs).2.2.1.trans (small s hs))
  have hqU:=pass _ ε qcont (fun s hs=>(old s hs).2.2.2.trans (small s hs))
  have diff:MaterialCombinedGeometricStop.physicalDifference q L n (tags h) H=C.hStar:=by
    rw [(ordinary_sections hn (tags h)).1] at hit
    cases ho:outgoing q L N (n+1) H C.hStar C.Rout (tags h) with
    | none =>rw [ho] at hit;cases hit
    | some te =>
      have t0:=((section_mem (q:=q) (L:=L) (hStar:=C.hStar) (Rout:=C.Rout) hH.1.le (tags h) (N-(n+1))).2 te
        (by simpa only [outgoing,if_pos (show n+1≤N from hn)] using ho)).1
      rw [ho,Option.bind_some] at hit
      exact ((first_spec ((BootstrapFiniteSections.monitors_continuous h h3 n).1.mono (Icc_subset_Icc t0 hH.2))).mp hit).2.1
  change unstable q L n μ H-unstable q L n (tags h 0) H=C.hStar at diff
  have hU:|unstable q L n μ H-C.hStar|≤ε:=by
    rw [show unstable q L n μ H-C.hStar=unstable q L n (tags h 0) H by linarith only [diff]]
    exact hqU
  obtain ⟨uEq,vEq,aBox,uBox,vBox,xBox,θ,tuple⟩:=SourceQuietChartPaths.coordinates box
  have shape:(action q L n μ H,unstable q L n μ H,stable q L n μ H)∈smallSaddleBox:=by
    change |unstable q L n μ H|≤1/16 at uBox
    change |stable q L n μ H|≤1/16 at vBox
    obtain ⟨a1,a2⟩:=abs_le.mp aBox
    exact ⟨⟨by change _≤Intrinsic.A γ.1.1 γ.1.2;linarith only [a1],
      by change Intrinsic.A γ.1.1 γ.1.2≤_;linarith only [a2]⟩,
      by simpa only [mem_Icc,neg_div] using abs_le.mp uBox,
      by simpa only [mem_Icc,neg_div] using abs_le.mp vBox⟩
  have close:=matchDist _ _ _ C.hStar θ 0 _ shape
    (by rw [abs_of_pos hr.1.2.2.1];linarith only [hu,hr.1.2.2.1]) xBox r.orbit hr.2.2.2.2.2.2.1.1
  have phys:=BootstrapCrossingState.centered_points h h3 1 n unit
  have hcfg:=phys.trans (congrArg pointsCLM tuple)
  simp only [sub_zero] at close
  have price:M*ε<ζ:=by dsimp only [ε];field_simp;nlinarith only [mul_pos hM hζ]
  have bound:‖centered h 1 n H-RotationNormalization.rotateConfiguration (Circle.exp θ) (r.config 0)‖<ζ:=
    hcfg ▸ (close.trans (mul_le_mul_of_nonneg_left (max_le (max_le ha (max_le hU hv)) hx) hM.le)).trans_lt price
  have reconstructed:=congrArg Prod.fst tuple
  change γ.1=Reconstruction.fromSaddle _ _ _ θ at reconstructed
  rw [uEq,vEq] at reconstructed
  obtain ⟨θ',hθ',he⟩:=BootstrapArcCoordinates.bounded_angle (Circle.exp θ)
  have mem:RotationNormalization.rotateConfiguration (Circle.exp θ) (r.config 0)∈SourceArcSetGeometry.arcSet C.Tplus r.config:=
    ⟨0,⟨le_rfl,hr.1.2.2.2.2.2.2.2.1.le⟩,θ',hθ',by rw [he]⟩
  refine ⟨⟨θ,reconstructed,bound⟩,(Metric.infDist_le_dist_of_mem mem).trans_lt (by simpa only [dist_eq_norm] using bound),?_⟩
  apply pass _ _ xcont
  intro s hs
  have measure:=(((before s hs).2.1 ⟨hs.1,le_rfl⟩ hn.le 1 (stage s hs)).1 s ⟨hs.1,le_rfl⟩).2.2.2.2.1
  rw [BootstrapChartConcentration.offset_eq_midpoint h h3 1 n (sub hs),norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (d_pos q L n).le),←div_eq_inv_mul]
  simpa only [mul_assoc] using measure

end EulerLean.Patch.BootstrapNewPositiveState
