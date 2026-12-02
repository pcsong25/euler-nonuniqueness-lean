import EulerLean.Patch.BootstrapPrefixForcingPrice

/-! The signed section time law (5.26) at the very same selector and
retained phase as the growth comparison. Its input is the actual outgoing
event of the receiver. The donor and positive events are recovered. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCommonSectionClock
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapChartMaterial BootstrapOutgoingPairReference
open SourceNormalizationJetsC1 BootstrapScatteringDirection BootstrapReceiverEquation BootstrapRegimeComparison
open CurrentWeightedDifferenceIntegral ReceiverShootingPhaseInterval BootstrapSectionDelayEndpoint BootstrapMeasuredSectionClock
open scoped Topology

theorem eventually_on_paths {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C →
      1024≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      ∃Cz>0,∃ζ₀>0,∀(B:BootstrapRegimeComparison.Constants),B.admissible → C.cstar=1/8 → B.κ=κ → B.Λ=K.Λ →
      ∀P:ℝ,∀tol>0,∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H tout:ℝ},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → BootstrapOriginalLowerData.Data h P n →
      n<N → BootstrapOriginalAdjacentLine.InitialGap h n → outgoing q L N n H C.hStar C.Rout (tags h)=some tout →
      ∃te∈Icc (0:ℝ) H,outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te ∧
      ∃ts∈Ioc te tout,positive q L N n H C.hStar C.Rout (tags h)=some ts ∧
      let S:=(ts-te)/tau q L n
      let ζ:=‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖
      ∀(Φ:Phases n) (G:Graphs n),(∀s∈Icc (0:ℝ) S,At C B h n Φ G te (time te (tau q L n) s)) →
      ∀θ:ℝ,Circle.exp θ=turn h (n+1) te → let ψ:=BootstrapSignedSectionTime.phase h n te θ Φ
      |amplitude h n te S C.hStar-SignedCoefficient.H ψ|<Cz*ζ+tol ∧
      ∀z∈Icc psiMinus psiPlus,∀k:ℤ,ψ=z+(k:ℝ)*Real.pi → ∀ζmax∈Icc ζ ζ₀,
        |tout/tau q L n-predicted q L C r n te (SignedCoefficient.H ψ)|<2*Cz/(lambda*mStar)*ζmax+tol := by
  dsimp only
  intro q h3 C r hr hOut hu hδ ha hk
  obtain ⟨Cz,hCz,run⟩:=BootstrapPrefixForcingPrice.eventually_on_paths hκ hκmax h3 C r hr hOut hu hδ ha hk
  let Z:=mStar/(4*Cz)
  have hm:=properties.1
  have hZ:0<Z:=div_pos hm (by positivity)
  have hZeq:Cz*Z=mStar/4:=by dsimp only [Z];field_simp
  refine ⟨Cz,hCz,Z,hZ,?_⟩
  intro B hB hcs hw hΛ P tol htol
  let J:=2/(lambda*mStar)
  let η:=min (mStar/8) (tol/(4*(1+J)))
  have hJ:0<J:=div_pos (by norm_num) (mul_pos lambda_pos hm)
  have hη:0<η:=lt_min (by positivity) (div_pos htol (by positivity))
  have hbudget:η+2*J*η<tol ∧ 2*η<tol:=by
    let b:=tol/(4*(1+J))
    have hb:0<b:=div_pos htol (by positivity)
    have hbEq:b*(4*(1+J))=tol:=div_mul_cancel₀ _ (by positivity)
    have hle:η≤b:=min_le_right ..
    have hJb:=mul_le_mul_of_nonneg_left hle hJ.le
    constructor <;> nlinarith only [hbEq,hle,hJb,hb,mul_pos hb hJ]
  filter_upwards [run B hB hcs hw hΛ η hη,BootstrapSectionChartOrigin.eventually_lower h3 P,
    eventually_clock_of_origin h3 hr B hB hu hδ ha hk hη,BootstrapSectionForcingCoefficient.eventually_model_of_origin
      h3 hr (by linarith only [hOut]) B hB hu hδ hη] with L paid origin clock signal
  intro N n hq h H tout hg hz hl hn gap hout
  have hi:=origin hl
  obtain ⟨te,hte,hd,ts,hts,hit,_,_,loglaw⟩:=clock hg hi hn hout
  let τ:=tau q L n
  let S:=(ts-te)/τ
  have hτ:=tau_pos q L n
  have hS:0≤S:=div_nonneg (sub_nonneg.mpr hts.1.le) hτ.le
  have he:time te τ S=ts:=by dsimp only [time,S];rw [mul_div_cancel₀ _ hτ.ne'];ring
  have hts':=(BootstrapFiniteSections.positive_iff h h3 hg.2.2.choose_spec.2.1.1 hn hd).mp hit
  have hD:physical h n te S=C.hStar:=by rw [physical,he,hts'.2.1]
  refine ⟨te,hte,hd,ts,hts,hit,?_⟩
  intro Φ G hats θ hθ
  let ψ:=BootstrapSignedSectionTime.phase h n te θ Φ
  let A:=amplitude h n te S C.hStar
  let D:=SignedCoefficient.H ψ
  let ζ:=‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖
  let F:=∫v in 0..S,weight (nativeRate h n te) v*ReceiverCoefficient.actualForcing (normalizedShift r) (timeRatio q L n) ψ v
  have hAF:=paid hg hz hl.1 hn gap hd hS (he.trans_le hts'.1.2)
    (BootstrapPositiveSection.chart_before hn hit he.le) hats θ hθ S ⟨hS,le_rfl⟩
  rw [hD] at hAF
  have hA:weight (nativeRate h n te) S*C.hStar/epsilon q L n=A:=by
    unfold A amplitude weight;ring
  rw [hA] at hAF
  have hSig:= (signal hg hi hn hd hit ψ).2
  change |A-F|<Cz*ζ+η at hAF
  change |F-D|<η at hSig
  have hAD:|A-D|<Cz*ζ+2*η:=(abs_sub_le A F D).trans_lt ((add_lt_add hAF hSig).trans_eq (by ring))
  refine ⟨hAD.trans (add_lt_add_right hbudget.2 _),?_⟩
  intro z hI k hk ζmax hζ
  have hH:= (MaterialReceiverSectionPhase.at_mod_pi (normalizedShift r) (timeRatio q L n) ψ z k hk).2
  have hpos:mStar≤D:=((properties.2.2.2.2.2.2.2 _ hI).1.trans_eq hH.symm)
  have hnear:=mul_le_mul_of_nonneg_left (hζ.1.trans hζ.2) hCz.le
  have hηm:η≤mStar/8:=min_le_left ..
  have hclose:|A-D|≤mStar/2:=by linarith only [hAD,hnear,hZeq,hηm]
  have hh:=loglaw hm hpos hclose
  change |tout/τ-predicted q L C r n te D|<η+J*|A-D| at hh
  have hcoef:J*Cz=2*Cz/(lambda*mStar):=by dsimp only [J];ring
  rw [←hcoef]
  have hmono:=mul_le_mul_of_nonneg_left hζ.1 (mul_nonneg hJ.le hCz.le)
  nlinarith only [hh,mul_lt_mul_of_pos_left hAD hJ,hbudget.1,hmono]

end EulerLean.Patch.BootstrapCommonSectionClock
