import EulerLean.Patch.BootstrapDelayedComparison
import EulerLean.Patch.BootstrapScalarLeadingSupply
import EulerLean.Patch.Proposition51

/-! Recover the original signed guard at its first initialization. The delayed
regime and every original query share the same Euler histories, real phase,
Fourier profiles, rate and donor clock. The scale precedes every finite index. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapDelayedSignedRecovery
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeComparison
open BootstrapComparisonRunningErrors SourceNormalizationJetsC1 BootstrapSectionTimes Definition41
open BootstrapScatteringDirection ReceiverShootingPhaseInterval CurrentWeightedDifferenceIntegral
open BootstrapDelayedComparison

/-- One true shooting phase on a prefix where the original lower guard is active. -/
def Signed {q L:ℝ} {N n:ℕ} {hq:1<q} (B:Constants) (h:Pair q L N hq) (te S θ:ℝ) (Φ:Phases n):Prop:=
  B.sEnt≤S → ∃z∈Icc psiMinus psiPlus,∃k:ℤ,BootstrapSignedSectionTime.phase h n te θ Φ=z+(k:ℝ)*Real.pi

theorem eventually_on_delayed {cw Cw ent κ q:ℝ} (hcw:0<cw) (supply:BootstrapScalarLeadingSupply.Holds cw Cw ent)
    (hκ:0<κ) (hκmax:κ≤1/4) (h3:3≤q) (C:BootstrapRegimeGeometry.Constants) (r:Reference) (hr:r.valid C)
    (hOut:1024≤C.Kout) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout):
    ∃Z>0,∀(B:Constants),B.admissible → B.cw=cw → B.sEnt=ent → C.cstar=1/8 → B.κ=κ → B.Λ=(BootstrapCommonGraphs.selected hκ hκmax).Λ →
    ∀ᶠL:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te S θ:ℝ} {Φ:Phases n} {G:Graphs n},
    Regime C (delayed B) r h H → BootstrapDonorImpulse.InitiallyZero h → BootstrapOriginalLowerData.Matching h n →
    n<N → BootstrapOriginalAdjacentLine.InitialGap h n → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
    Proposition51.Chart C h n H te S → Proposition51.Tracks C (delayed B) h n Φ G te S →
    ‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖≤Z → Circle.exp θ=turn h (n+1) te → Signed B h te S θ Φ →
    (∀v∈Icc B.sEnt S,B.cw*epsilon q L n<weight (rate h te n Φ) v*(diff h te Φ v).1.2.1) ∧
    Proposition51.Tracks C B h n Φ G te S:=by
  obtain ⟨Z,hZ,raw⟩:=supply hκ hκmax h3 C r hr hOut hu hδ ha hk
  refine ⟨Z,hZ,?_⟩
  intro B hB hc he hcs hw hΛ
  filter_upwards [raw (delayed B) (admissible hB) hcs hw hΛ,eventually_gt_atTop (0:ℝ)] with L scalar hL
  intro N n hq h H te S θ Φ G hg hz hm hn gap hit chart tracks near hturn signed
  obtain ⟨_,_,lower⟩:=scalar hg hz hm hn gap hit chart.1 chart.2.1 chart.2.2 tracks near θ hturn
  have low (v:ℝ) (hv:v∈Icc B.sEnt S):B.cw*epsilon q L n<weight (rate h te n Φ) v*(diff h te Φ v).1.2.1:=by
    obtain ⟨z,hi,k,hp⟩:=signed (hv.1.trans hv.2)
    rw [hc]
    exact lower z hi k hp v ⟨he ▸ hv.1,hv.2⟩
  refine ⟨low,?_⟩
  intro v hv
  apply original_at (tracks v hv)
  have inv:(time te (tau q L n) v-te)/tau q L n=v:=by unfold time;rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (tau_pos ..).ne']
  rw [inv]
  intro hstart
  exact ((mul_lt_mul_of_pos_right (half_lt_self (hc ▸ hcw)) (epsilon_pos hL q n)).trans (low v ⟨hstart,hv.2⟩)).le

end EulerLean.Patch.BootstrapDelayedSignedRecovery
