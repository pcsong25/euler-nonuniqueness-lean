import EulerLean.Patch.BootstrapComparisonIntegral
import EulerLean.Patch.BootstrapMeasuredReceiverSystem

/-! The measured receiver equation and its weighted comparison remainder on the same
physical interval, for one choice of phases and graphs and every real donor-angle lift. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapMeasuredReceiverComparison
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapChartMaterial BootstrapCoarserGraphHistory BootstrapAdjacentLine BootstrapScatteringDirection
open BootstrapReceiverEquation BootstrapReceiverNativeSystem SourceNormalizationJetsC1

theorem eventually_on_regime {κ : ℝ} (hκ : 0<κ) (hκmax : κ≤1/4) :
    ∃K:Parameters,K.valid κ ∧ ∀{q:ℝ},3≤q → ∀{C:BootstrapRegimeGeometry.Constants} {r:Reference},r.valid C →
      ∀B:BootstrapRegimeComparison.Constants,B.admissible → C.cstar=1/8 → 1024≤C.Kout →
      2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout → B.κ=κ → B.Λ=K.Λ →
      ∃A≥(1:ℝ),∀δout>(0:ℝ),∀tol>(0:ℝ),∀ᶠ L:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {H:ℝ},
        (hg:Regime C B r h H) → BootstrapDonorImpulse.InitiallyZero h → ∀n<N,∃(Φ:Phases n) (G:Graphs n),
        ∀{te S:ℝ},outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S →
        let T:=time te (tau q L n) S
        T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
        let e:=turn h (n+1) te
        let φQ:=Φ (Fin.last n) 0
        let line:=mean h 1 n te-mean h 1 (n+1) te
        At C B h n Φ G te T ∧ Proposition52Measured.At hg n te S A δout ∧
          BootstrapComparisonIntegral.Bound B h n Φ G te S tol ∧ line≠0 ∧
          (∀s∈Icc (0:ℝ) S,lambda/2≤nativeRate h n te s) ∧
          ∀θ:ℝ,Circle.exp θ=e → (Circle.exp θ:Plane)=ExitMap.exitDirection (centered h 1 (n+1) te) ∧
            MaterialReceiverSectionPhase.relative (canonicalTags h 1) n te θ φQ=
              θ+φQ te+Real.pi/4-2*Complex.arg line ∧ Equation h r n te S θ Φ ∧ Weighted h r n te S θ Φ := by
  obtain ⟨K,hK,hcompare⟩:=BootstrapComparisonIntegral.eventually_on_prefix_of_zero hκ hκmax
  refine ⟨K,hK,?_⟩
  intro q h3 C r hr B hB hcs hKout hU hδ ha hk hκeq hΛ
  obtain ⟨A,hA,hmeasure⟩:=BootstrapMeasuredReceiverSystem.eventually_on_regime_of_zero h3 hr hKout hU hδ ha hk
  refine ⟨A,hA,?_⟩
  intro δout hδout tol htol
  have h16:16≤C.Kout:=by linarith only [hKout]
  filter_upwards [hmeasure B δout hδout,hcompare h3 C B hr.1 hB hcs h16 hU hδ ha hk hκeq hΛ tol htol]
    with L hmeasurement hcomparison
  intro N hq h H hg hzero n hn
  obtain ⟨Φ,G,hmeasureAt⟩:=hmeasurement hg hzero n hn
  refine ⟨Φ,G,?_⟩
  intro te S hit hS
  dsimp only
  intro hend hc
  have hAt (s:ℝ) (hs:s∈Icc (0:ℝ) S):At C B h n Φ G te (time te (tau q L n) s):=by
    have hstop:time te (tau q L n) s≤time te (tau q L n) S:=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 (tau_pos q L n).le)
    exact (hmeasureAt hit hs.1 (hstop.trans hend) (BootstrapCoarserCharts.charts_on_prefix hc le_rfl hstop 1)).1
  have ray:=hmeasureAt hit hS hend hc
  have integrated:=hcomparison hg hzero n hn Φ G te S hit hS hend hc hAt
  refine ⟨ray.1,ray.2.1,integrated,ray.2.2.1,ray.2.2.2.1,?_⟩
  intro θ hθ
  obtain ⟨hdir,hline,heq,hw,_⟩:=ray.2.2.2.2 θ hθ
  exact ⟨hdir,hline,heq,hw⟩

end EulerLean.Patch.BootstrapMeasuredReceiverComparison
