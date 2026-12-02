import EulerLean.Patch.BootstrapSignedSectionTime
import EulerLean.Patch.BootstrapMeasuredOutgoingSection
import EulerLean.Patch.BootstrapPresectionMaximum
import EulerLean.Patch.BootstrapMeasuredFullRemainder

/-! Lemma 5.9 on the actual common stopped histories. Both terms in the
signed crossing amplitude are paid. The uniform error in the logarithm
depends on the positive phase margin and the measured donor discrepancy. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapChartMaterial BootstrapOutgoingPairReference
open SourceNormalizationJetsC1 BootstrapScatteringDirection BootstrapAdjacentLine BootstrapReceiverEquation
open CurrentWeightedDifferenceIntegral BootstrapSectionDelayEndpoint BootstrapRegimeComparison
open BootstrapMeasuredSectionClock BootstrapMeasuredSectionAmplitude ReceiverShootingPhaseInterval
open BootstrapCoarserGraphHistory (Parameters)

theorem lemma_5_9 {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    ∃K:Parameters,K.valid κ ∧ ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C →
      1024≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      ∃Cz>0,∃ζ₀>0,∀(B:BootstrapRegimeComparison.Constants),B.admissible → C.cstar=1/8 → B.κ=κ → B.Λ=K.Λ →
      ∀P:ℝ,∀tol>0,∀ᶠ L:ℝ in atTop,∀{H tout:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq},
      Regime C B r h H → BootstrapOriginalLowerData.Data h P n → BootstrapDonorImpulse.InitiallyZero h →
      BootstrapOriginalAdjacentLine.InitialGap h n → n<N → outgoing q L N n H C.hStar C.Rout (tags h)=some tout →
      ∃te∈Icc (0:ℝ) H,outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te ∧
      ∃ts∈Ioc te tout,positive q L N n H C.hStar C.Rout (tags h)=some ts ∧
      ∃(Φ:Phases n) (G:Graphs n),let S:=(ts-te)/tau q L n
      (∀v∈Icc (0:ℝ) S,At C B h n Φ G te (time te (tau q L n) v)) ∧
      ∀θ:ℝ,Circle.exp θ=turn h (n+1) te →
      let ψ:=BootstrapSignedSectionTime.phase h n te θ Φ
      let ζ:=‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖
      let A:=amplitude h n te S C.hStar
      let D:=SignedCoefficient.H ψ
      (Circle.exp θ:Plane)=ExitMap.exitDirection (centered h 1 (n+1) te) ∧
      |A-D|<Cz*ζ+tol ∧ ∀z∈Icc psiMinus psiPlus,∀k:ℤ,ψ=z+(k:ℝ)*Real.pi →
        ∀ζmax∈Icc ζ ζ₀,mStar≤D ∧
          |tout/tau q L n-predicted q L C r n te D|<2*Cz/(lambda*mStar)*ζmax+tol := by
  obtain ⟨K,hK,full⟩:=BootstrapMeasuredFullRemainder.eventually_on_prefix hκ hκmax
  refine ⟨K,hK,?_⟩
  intro q h3 C r hr hOut hu hδ ha hk
  obtain ⟨Cr,hCr,price⟩:=full h3 C r hr hOut hu hδ ha hk
  let Cz:=2*Cr
  have hCz:0<Cz:=mul_pos (by norm_num) hCr
  let Z:=mStar/(4*Cz)
  have hm:0<mStar:=properties.1
  have hZ:0<Z:=div_pos hm (by positivity)
  have hZeq:Cz*Z=mStar/4:=by dsimp only [Z];field_simp
  refine ⟨Cz,hCz,Z,hZ,?_⟩
  intro B hB hcs hκeq hΛ P tol htol
  let J:=2/(lambda*mStar)
  have hJ:0<J:=div_pos (by norm_num) (mul_pos lambda_pos hm)
  let b:=tol/(4*(1+J))
  let δ:=min (mStar/12) b
  have hb:0<b:=div_pos htol (by positivity)
  have hδp:0<δ:=lt_min (by positivity) hb
  have hsmall:δ≤mStar/12:=min_le_left ..
  have htot:δ+3*J*δ<tol:=by
    have he:b*(4*(1+J))=tol:=div_mul_cancel₀ _ (by positivity)
    have hδb:δ≤b:=min_le_right ..
    nlinarith only [he,hδb,mul_le_mul_of_nonneg_left hδb hJ.le,hb,mul_pos hJ hb]
  have h3δ:3*δ<tol:=by
    have he:b*(4*(1+J))=tol:=div_mul_cancel₀ _ (by positivity)
    have hδb:δ≤b:=min_le_right ..
    nlinarith only [he,hδb,hb,mul_pos hJ hb]
  filter_upwards [BootstrapSectionChartOrigin.eventually_lower h3 P,
    BootstrapMeasuredSectionClock.eventually_clock_of_origin h3 hr B hB hu hδ ha hk hδp,
    BootstrapMeasuredSectionAmplitude.eventually_amplitude_of_zero h3 hr hOut B hB hu hδ ha hk hδp,
    BootstrapPresectionMaximum.eventually_inherited h3 hr B hB hcs hu hδ ha hk hδp,
    price B hB hcs hκeq hΛ δ hδp] with L origin clock amplitudeBound inherited remainder
  intro H tout N n hq h hg hl hz gap hn hout
  have hi:=origin hl
  obtain ⟨te,hte,hd,ts,hts,hit,_,_,hlog⟩:=clock hg hi hn hout
  obtain ⟨Φ,G,hamp⟩:=amplitudeBound hg hz n hn hi
  obtain ⟨_,hAt,hamplitude⟩:=hamp hd hit
  let τ:=tau q L n
  let S:=(ts-te)/τ
  have hτ:=tau_pos q L n
  have hS:0≤S:=div_nonneg (sub_nonneg.mpr hts.1.le) hτ.le
  have he:time te τ S=ts:=by dsimp only [time,S];rw [mul_div_cancel₀ _ hτ.ne'];ring
  have htsH:=((BootstrapFiniteSections.positive_iff h h3 hg.2.2.choose_spec.2.1.1 hn hd).mp hit).1.2
  have hrem:=remainder hg hz hn gap hd hS (he.trans_le htsH) (BootstrapPositiveSection.chart_before hn hit he.le) hAt
  have hentry:=inherited hg hz hl.1 hn hd
  refine ⟨te,hte,hd,ts,hts,hit,Φ,G,hAt,?_⟩
  intro θ hθ
  let ψ:=BootstrapSignedSectionTime.phase h n te θ Φ
  let A:=amplitude h n te S C.hStar
  let D:=SignedCoefficient.H ψ
  let ζ:=‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖
  obtain ⟨hdir,_,hcmp⟩:=hamplitude θ hθ
  have hR:=(hrem θ hθ).2 S ⟨hS,le_rfl⟩
  have hcent:error h r (n+1) te (turn h (n+1) te)≤2*ζ:=BootstrapMeasuredOutgoingSection.discrepancy_le ..
  have hcost:=mul_le_mul_of_nonneg_left hcent hCr.le
  have hAD:|A-D|<Cz*ζ+3*δ:=by
    change |A-D| < |physical h n te 0|/epsilon q L n+
      (∫v in 0..S,weight (nativeRate h n te) v*|residual h r n te θ Φ v|)/epsilon q L n+δ at hcmp
    dsimp only [Cz]
    nlinarith only [hcmp,hentry,hR,hcost]
  refine ⟨hdir,hAD.trans (add_lt_add_right h3δ _),?_⟩
  intro z hI k hcong ζmax hζ
  have hD:mStar≤D:=by
    have hEq:=(MaterialReceiverSectionPhase.at_mod_pi (normalizedShift r) (timeRatio q L n) ψ z k hcong).2
    exact ((properties.2.2.2.2.2.2.2 _ hI).1.trans_eq hEq.symm)
  have hζZ:=mul_le_mul_of_nonneg_left (hζ.1.trans hζ.2) hCz.le
  have hclose:|A-D|≤mStar/2:=by linarith only [hAD,hζZ,hZeq,hsmall]
  have htime:=hlog hm hD hclose
  change |tout/τ-predicted q L C r n te D|<δ+J*|A-D| at htime
  have hp:=mul_lt_mul_of_pos_left hAD hJ
  have hC:J*Cz=2*Cz/(lambda*mStar):=by dsimp only [J];ring
  have hmono:=mul_le_mul_of_nonneg_left hζ.1 (mul_nonneg hJ.le hCz.le)
  refine ⟨hD,?_⟩
  rw [←hC]
  nlinarith only [htime,hp,htot,hmono]

end EulerLean.Patch
