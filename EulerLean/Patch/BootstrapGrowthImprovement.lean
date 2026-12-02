import EulerLean.Patch.BootstrapUniversalGrowthModel
import EulerLean.Patch.BootstrapPrefixForcingPrice

/-! Strict improvement of the weighted unstable coordinate on every original
stopped chart prefix. The three leading allowances precede all reference
geometry. The normalized entrance difference and signed residual are paid on
the same physical histories and the same supplied graph and phase paths. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapGrowthImprovement
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapChartMaterial BootstrapOutgoingPairReference
open SourceNormalizationJetsC1 BootstrapScatteringDirection BootstrapReceiverEquation BootstrapRegimeComparison
open CurrentWeightedDifferenceIntegral BootstrapMeasuredSectionAmplitude ReceiverShootingPhaseInterval
open scoped Topology

theorem eventually_on_paths :
    ∃cw>0,∃Cw>cw,∃ent>0,∀{κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4),
      let K:=BootstrapCommonGraphs.selected hκ hκmax
      ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C →
      1024≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      ∃ζ₀>0,∀(B:BootstrapRegimeComparison.Constants),B.admissible → C.cstar=1/8 → B.κ=κ → B.Λ=K.Λ →
      ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te S:ℝ} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → BootstrapOriginalLowerData.Matching h n →
      n<N → BootstrapOriginalAdjacentLine.InitialGap h n → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      0≤S → let t:=time te (tau q L n)
      t S≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart (t S) →
      (∀s∈Icc (0:ℝ) S,At C B h n Φ G te (t s)) →
      ‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖≤ζ₀ →
      ∀θ:ℝ,Circle.exp θ=turn h (n+1) te → let ψ:=BootstrapSignedSectionTime.phase h n te θ Φ
      let W:=weight (nativeRate h n te)
      let ε:=epsilon q L n
      (∀s∈Icc (0:ℝ) S,|W s*physical h n te s|≤(Cw-1)*ε) ∧
      ∀z∈Icc psiMinus psiPlus,∀k:ℤ,ψ=z+(k:ℝ)*Real.pi →
      ∀s∈Icc ent S,cw*ε<W s*physical h n te s := by
  obtain ⟨U,hU,ent,he,primitive⟩:=BootstrapUniversalGrowthModel.exists_leading
  have hm:=properties.1
  have hm1:=properties.2.1
  refine ⟨mStar/2,half_pos hm,U+2,by linarith only [hU,hm1],ent,he,?_⟩
  intro κ hκ hκmax
  dsimp only
  intro q h3 C r hr hOut hu hδ ha hk
  obtain ⟨Cr,hCr,price⟩:=BootstrapPrefixForcingPrice.eventually_on_paths hκ hκmax h3 C r hr hOut hu hδ ha hk
  let Z:=mStar/(16*Cr)
  let E:=mStar/16
  have hZ:0<Z:=div_pos hm (by positivity)
  have hE:0<E:=by dsimp only [E];positivity
  have hCZ:Cr*Z=mStar/16:=by dsimp only [Z];field_simp
  have h16:16≤C.Kout:=by linarith only [hOut]
  refine ⟨Z,hZ,?_⟩
  intro B hB hcs hκeq hΛ
  filter_upwards [price B hB hcs hκeq hΛ E hE,primitive h3 C r hr h16 hu hδ B hB,
    eventually_gt_atTop (0:ℝ)] with L paid hF hL
  intro N n hq h H te S Φ G hg hz hmatch hn gap hd hS ht hc hats hnear θ hθ
  let a:=nativeRate h n te
  let W:=weight a
  let σ:=epsilon q L n
  let ψ:=BootstrapSignedSectionTime.phase h n te θ Φ
  let f:=ReceiverCoefficient.actualForcing (normalizedShift r) (timeRatio q L n) ψ
  let F:=fun s=>∫v in 0..s,W v*f v
  have hσ:0<σ:=epsilon_pos hL q n
  have hf:=hF hg hn hd hS ht hc ψ
  have hprice:=paid hg hz hmatch hn gap hd hS ht hc hats θ hθ
  have hζ:Cr*‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖≤mStar/16:=
    (mul_le_mul_of_nonneg_left hnear hCr.le).trans_eq hCZ
  have close (s:ℝ) (hs:s∈Icc (0:ℝ) S):|W s*physical h n te s/σ-F s|≤mStar/8:=by
    apply (hprice s hs).le.trans
    dsimp only [E]
    linarith only [hζ]
  constructor
  · intro s hs
    have hlu:|F s|≤U:=(BootstrapActiveScalarIdentity.abs_primitive (a:=a) (f:=f) hs.1).trans (hf.1 s hs)
    have htri:=abs_add_le (W s*physical h n te s/σ-F s) (F s)
    rw [sub_add_cancel] at htri
    have hsum:=htri.trans (add_le_add (close s hs) hlu)
    rw [abs_div,abs_of_pos hσ] at hsum
    exact (div_le_iff₀ hσ).mp (hsum.trans (by linarith only [hm1]))
  · intro z hI k hk s hs
    have hflo:=hf.2 z hI k hk s hs
    change 7*mStar/8≤F s at hflo
    have herr:=(abs_le.mp (close s ⟨he.le.trans hs.1,hs.2⟩)).1
    exact (lt_div_iff₀ hσ).mp (by linarith only [hflo,herr,hm])

end EulerLean.Patch.BootstrapGrowthImprovement
