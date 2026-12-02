import EulerLean.Patch.Proposition52Measured
import EulerLean.Patch.BootstrapReceiverNativeSystem

/-! The common measured direction in the signed receiver equation (5.1),
its closed-time integrating factor, and the material tensor (5.3). -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapMeasuredReceiverSystem
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapRegimeComparison BootstrapChartMaterial
open BootstrapScatteringDirection BootstrapAdjacentLine BootstrapOutgoingPairReference SourceNormalizationJetsC1
open BootstrapReceiverEquation BootstrapReceiverNativeSystem
open private true_mean from EulerLean.Patch.UpperGradientMaterialMeans

theorem true_line {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (k:ℕ) (t:ℝ) :
    MaterialReceiverSectionPhase.line (canonicalTags h 1) k t=mean h 1 k t-mean h 1 (k+1) t := by
  exact congrArg₂ (·-·) (true_mean _ _) (true_mean _ _)

theorem eventually_on_regime_of_zero {q:ℝ} (h3:3≤q) {C:BootstrapRegimeGeometry.Constants} {r:Reference}
    (hr:r.valid C) (hK:1024≤C.Kout) (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) :
    ∃A≥(1:ℝ),∀B:BootstrapRegimeComparison.Constants,∀δout>(0:ℝ),∀ᶠ L:ℝ in atTop,
      ∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {H:ℝ},
      (hg:Regime C B r h H) → BootstrapDonorImpulse.InitiallyZero h → ∀n<N,∃(Φ:Phases n) (G:Graphs n),
      ∀{te S:ℝ},outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S →
      let τ:=tau q L n
      let T:=time te τ S
      T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
      let e:=turn h (n+1) te
      let φQ:=Φ (Fin.last n) 0
      let line:=mean h 1 n te-mean h 1 (n+1) te
      BootstrapRegimeComparison.At C B h n Φ G te T ∧ Proposition52Measured.At hg n te S A δout ∧ line≠0 ∧
      (∀s∈Icc (0:ℝ) S,lambda/2≤nativeRate h n te s) ∧
      ∀θ:ℝ,Circle.exp θ=e →
        (Circle.exp θ:Plane)=ExitMap.exitDirection (centered h 1 (n+1) te) ∧
        MaterialReceiverSectionPhase.relative (canonicalTags h 1) n te θ φQ=
          θ+φQ te+Real.pi/4-2*Complex.arg line ∧
        Equation h r n te S θ Φ ∧ Weighted h r n te S θ Φ ∧ ∀s:ℝ,
          ReceiverCoefficient.actualMoment (normalizedShift r) (timeRatio q L n) θ s=
            ReceiverCoefficient.actualMoment (normalizedShift r) (timeRatio q L n) (angle h (n+1) te) s := by
  have h16:16≤C.Kout:=by linarith only [hK]
  obtain ⟨A,hA,hexp⟩:=proposition_5_2_measured_of_zero h3 hr hK hU hδ ha hk
  refine ⟨A,hA,?_⟩
  intro B δout hδout
  filter_upwards [hexp B δout hδout,BootstrapReceiverNativeSystem.eventually_on_regime h3 C hr.1 h16 hU hδ,
    eventually_scale_admissible h3] with L hexp hsys hl
  intro N hq h H hg hzero n hn
  obtain ⟨_,_,_,hactive⟩:=hsys hg
  obtain ⟨Φ,G,hpre⟩:=hactive n hn
  refine ⟨Φ,G,?_⟩
  intro te S hout hS
  dsimp only
  intro hend hchart
  have hm:=(hexp hg hzero).2 n hn hout hS hend
  have hstored:=hpre te S hout hS hend hchart
  have hte:=(BootstrapOutgoingPairGeometry.entry_mem hg hn hout).1
  have hzero:=(hm.2.2.2 0 ⟨le_rfl,hS⟩).2.2.1.1
  have hD:=D_pos (L_pos_of_log_eight_le hl.1) q n
  have hline:mean h 1 n te-mean h 1 (n+1) te≠0:=by
    intro hz
    simp only [time,mul_zero,add_zero,hz,smul_zero,norm_zero] at hzero
    linarith
  refine ⟨hstored.1,hm,hline,fun s hs=>(hstored.2.2.2.2 s hs).1,?_⟩
  intro θ hθ
  have heq:=on_prefix hg hl.1 hl.2 h16 hU hδ hte hS hend hchart hstored.1.1 θ
  refine ⟨(congrArg Subtype.val hθ).trans hm.1.2.1,?_,heq,integrate hS heq,?_⟩
  · rw [MaterialReceiverSectionPhase.relative,true_line]
  · intro s
    simp only [ReceiverCoefficient.actualMoment,hθ,turn]

theorem eventually_on_regime {q:ℝ} (h3:3≤q) {C:BootstrapRegimeGeometry.Constants} {r:Reference}
    (hr:r.valid C) (hK:1024≤C.Kout) (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) :
    ∃A≥(1:ℝ),∀B:BootstrapRegimeComparison.Constants,∀δout>(0:ℝ),∀ᶠ L:ℝ in atTop,
      ∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {H P ψ:ℝ} {w:VortexState},
      (hg:Regime C B r h H) → Prepared h P w ψ → ∀n<N,∃(Φ:Phases n) (G:Graphs n),
      ∀{te S:ℝ},outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S →
      let τ:=tau q L n
      let T:=time te τ S
      T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
      let e:=turn h (n+1) te
      let φQ:=Φ (Fin.last n) 0
      let line:=mean h 1 n te-mean h 1 (n+1) te
      BootstrapRegimeComparison.At C B h n Φ G te T ∧ Proposition52Measured.At hg n te S A δout ∧ line≠0 ∧
      (∀s∈Icc (0:ℝ) S,lambda/2≤nativeRate h n te s) ∧
      ∀θ:ℝ,Circle.exp θ=e →
        (Circle.exp θ:Plane)=ExitMap.exitDirection (centered h 1 (n+1) te) ∧
        MaterialReceiverSectionPhase.relative (canonicalTags h 1) n te θ φQ=
          θ+φQ te+Real.pi/4-2*Complex.arg line ∧
        Equation h r n te S θ Φ ∧ Weighted h r n te S θ Φ ∧ ∀s:ℝ,
          ReceiverCoefficient.actualMoment (normalizedShift r) (timeRatio q L n) θ s=
            ReceiverCoefficient.actualMoment (normalizedShift r) (timeRatio q L n) (angle h (n+1) te) s := by
  obtain ⟨A,hA,all⟩:=eventually_on_regime_of_zero h3 hr hK hU hδ ha hk
  refine ⟨A,hA,?_⟩
  intro B δout hδout
  filter_upwards [all B δout hδout] with L useAt
  intro N hq h H P ψ w hg hp
  exact useAt hg (BootstrapDonorImpulse.initiallyZero_of_prepared hg hp)

end EulerLean.Patch.BootstrapMeasuredReceiverSystem
