import EulerLean.Patch.BootstrapActiveScalarIdentity
import EulerLean.Patch.BootstrapPresectionMaximum
import EulerLean.Patch.BootstrapCommonFullRemainder
import EulerLean.Patch.BootstrapMeasuredOutgoingSection

/-! An arbitrary attained prefix, with its real measured donor angle, on the
common graph selector. The physical entrance and full weighted remainder
are bounded before the lower bound for the signed forcing is used. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPrefixForcingPrice
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapChartMaterial BootstrapOutgoingPairReference
open SourceNormalizationJetsC1 BootstrapScatteringDirection BootstrapReceiverEquation BootstrapRegimeComparison
open CurrentWeightedDifferenceIntegral BootstrapActiveScalarIdentity

theorem eventually_on_paths {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C →
      1024≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      ∃Cz>0,∀(B:BootstrapRegimeComparison.Constants),B.admissible → C.cstar=1/8 → B.κ=κ → B.Λ=K.Λ →
      ∀tol>0,∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te S:ℝ} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → BootstrapOriginalLowerData.Matching h n →
      n<N → BootstrapOriginalAdjacentLine.InitialGap h n → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      0≤S → let t:=time te (tau q L n)
      t S≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart (t S) →
      (∀s∈Icc (0:ℝ) S,At C B h n Φ G te (t s)) →
      ∀θ:ℝ,Circle.exp θ=turn h (n+1) te → let ψ:=BootstrapSignedSectionTime.phase h n te θ Φ
      let W:=weight (nativeRate h n te)
      let f:=ReceiverCoefficient.actualForcing (normalizedShift r) (timeRatio q L n) ψ
      let ζ:=‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖
      ∀s∈Icc (0:ℝ) S,|W s*physical h n te s/epsilon q L n-(∫v in 0..s,W v*f v)|<Cz*ζ+tol := by
  dsimp only
  intro q h3 C r hr hOut hu hδ ha hk
  have h16:16≤C.Kout:=by linarith only [hOut]
  obtain ⟨Cr,hCr,price⟩:=BootstrapCommonFullRemainder.eventually_on_prefix hκ hκmax h3 C r hr hOut hu hδ ha hk
  refine ⟨2*Cr,mul_pos (by norm_num) hCr,?_⟩
  intro B hB hcs hκeq hΛ tol htol
  have hE:0<tol/3:=by positivity
  filter_upwards [price B hB hcs hκeq hΛ (tol/3) hE,
    BootstrapPresectionMaximum.eventually_inherited h3 hr B hB hcs hu hδ ha hk hE,
    eventually_scale_admissible h3] with L hR init hl
  intro N n hq h H te S Φ G hg hz hm hn gap hd hS ht hc hats θ hθ s hs
  have eq:=on_prefix hg hl.1 hl.2 h16 hu hδ (BootstrapOutgoingPairGeometry.entry_mem hg hn hd).1
    hS ht hc (hats S ⟨hS,le_rfl⟩).1 θ
  have hh:=(normalized (L_pos_of_log_eight_le hl.1) (BootstrapReceiverNativeSystem.integrate hS eq) hs).2
  have hrem:=(hR hg hz hn gap hd hS ht hc hats θ hθ).2 s hs
  have hinit:=init hg hz hm hn hd
  let ζ:=‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖
  have hζ:error h r (n+1) te (turn h (n+1) te)≤2*ζ:=BootstrapMeasuredOutgoingSection.discrepancy_le ..
  apply hh.trans_lt
  apply (add_le_add hinit hrem).trans_lt
  have he:=mul_le_mul_of_nonneg_left hζ hCr.le
  change _<2*Cr*ζ+tol
  linarith only [he,htol]

end EulerLean.Patch.BootstrapPrefixForcingPrice
