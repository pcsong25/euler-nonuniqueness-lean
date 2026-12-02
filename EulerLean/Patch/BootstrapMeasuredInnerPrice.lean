import EulerLean.Patch.BootstrapMeasuredProjectionPrice
import EulerLean.Patch.ReceiverRemainderPrices
import EulerLean.Patch.BootstrapMeasuredUpperSampling

/-! Integration of the actual inner remainder on the receiver interval.
The four-component donor discrepancy carries a fixed coefficient. All other
upper-field, moving-line and trajectory errors are uniformly small at large L. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapMeasuredInnerPrice
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapOutgoingPairReference BootstrapRegimeComparison BootstrapChartMaterial SourceNormalizationJetsC1
open CurrentWeightedDifferenceIntegral WeightedPhysicalGradientTails ReceiverCoefficient BootstrapScatteringDirection
open HierarchyQuietSelectedLowerCoordinateC1 ReceiverFineWeightedIntegral ActualReceiverCenteredPaths

theorem eventually_on_prefix {q:ℝ} (h3:3≤q) {C:BootstrapRegimeGeometry.Constants} {r:Reference} (hr:r.valid C)
    (hK:1024≤C.Kout) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) :
    ∃Cz>0,∀(B:BootstrapRegimeComparison.Constants),B.admissible → ∃c>(0:ℝ),c≤1 ∧ ∃Cr≥(0:ℝ),
    ∀ᶠ L:ℝ in atTop,∀Cevt≥(1:ℝ),
    ∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te S:ℝ} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → n<N → BootstrapOriginalAdjacentLine.InitialGap h n →
      outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0<S → let T:=time te (tau q L n) S
      T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T → At C B h n Φ G te T →
      ∀θ:ℝ,Circle.exp θ=turn h (n+1) te →
      let φ:=Φ (Fin.last n)
      let R:=ActualReceiverInnerForcing.inner q L te N n (canonicalTags h) φ (normalizedShift r) θ (φ 0)
      let ζ:=error h r (n+1) te (turn h (n+1) te)
      Weighted (nativeRate h n te) (fun s=>|R s|/epsilon q L n) S (Cz*ζ+Cr*ReceiverRemainderLedger.terms q L c Cevt n) := by
  obtain ⟨J,hJ,hpoint⟩:=BootstrapMeasuredUpperSampling.eventually_pointwise h3 hr hK hu hδ ha hk
  obtain ⟨W,hW,hCost⟩:=WeightedUpperGradientEnvelope.bound lambda_pos
  obtain ⟨M,hM,hpaths⟩:=BootstrapMeasuredChartPaths.eventually_paths h3 C hr.1 hu hδ
  have hK16:16≤C.Kout:=by linarith only [hK]
  refine ⟨64*(W*J),by positivity,?_⟩
  intro B hB
  obtain ⟨c,hc,hc1,Jp,hJp,hproj⟩:=BootstrapMeasuredProjectionPrice.eventually_on_prefix h3 hr hK16 hu hδ ha hk B hB
  let Cp:=64*(W*J)
  let Cr:=3*Cp+2*Jp
  have hCp:0≤Cp:=by dsimp only [Cp];positivity
  refine ⟨c,hc,hc1,Cr,by dsimp only [Cr];positivity,?_⟩
  have hCs:=add_nonneg hB.2.2.2.2.2.2.2.2.2.1.le hr.1.2.2.2.2.2.2.2.1.le
  filter_upwards [hpoint B,hpaths,hproj,EarlyReceiverClock.eventually_base h3,
    BootstrapChartClock.eventually_preentry_clock h3 C B hCs zero_lt_one,eventually_scale_admissible h3] with L point paths proj base clock hl
  intro Cevt hev N n hq h H te S Φ G hg hzero hn gap hd hS
  dsimp only
  intro hend hc hat θ hθ
  let μ:=canonicalTags h
  let φ:=Φ (Fin.last n)
  let τ:=tau q L n
  let ε:=epsilon q L n
  let a:=nativeRate h n te
  let u:=normalizedShift r
  let ζ:=error h r (n+1) te (turn h (n+1) te)
  let E:=ζ+(eta q L (n+1))^2
  let p:=fun s=>actualParameters q L (μ 1) n (φ 1) (time te τ s)
  let sig:=MovingReceiverProjection.signal q L te n (μ 1) u θ p
  let f:=actualForcing u (timeRatio q L n) (MaterialReceiverSectionPhase.relative (μ 1) n te θ (φ 0))
  let R:=ActualReceiverInnerForcing.inner q L te N n μ φ u θ (φ 0)
  let Nl:=nonlinearRemainder q L te N n μ φ u θ
  let g:=fun s=>J*(1+te/τ+s)^6*UpperGradientMaterialMeans.errorSize q L E s n
  have he:=BootstrapOutgoingPairGeometry.entry_mem hg (Nat.succ_le_of_lt hn) hd
  have hAge:te/τ∈Icc (0:ℝ) 1:=⟨div_nonneg he.1 (tau_pos q L n).le,
    (clock hg hn te he (fun v hv=>(Option.some.inj (hd.symm.trans hv)).le)).le⟩
  have hL:=L_pos_of_log_eight_le hl.1
  have hε:0<ε:=epsilon_pos hL q n
  have hζ:0≤ζ:=(norm_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hE:0≤E:=add_nonneg hζ (sq_nonneg _)
  obtain ⟨_,hi,hrate,_⟩:=paths hg hn he.1 hS.le hend hc hat
  have hlow:∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lambda/2≤a s:=
    (ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioo (a:=(0:ℝ)) (b:=S))).mono
      (fun s hs=>(hrate s (Ioo_subset_Icc_self hs)).1)
  have hG:Weighted a g S (W*J*(1+te/τ)^6*WeightedUpperGradientEnvelope.cost q L E n):=by
    simpa only [abs_of_pos hJ] using hCost (C:=J) n h3 hL hE hAge.1 hS.le a hi hlow
  let P:=ReceiverRemainderLedger.terms q L c Cevt n
  have hP:0≤P:=ReceiverRemainderLedger.terms_nonneg hL (zero_le_one.trans hev) n
  have hε1:epsilon q L n≤1:=(base n).2.1.trans (Real.exp_le_one_iff.mpr (by linarith only [(base n).1]))
  have hprices:=ReceiverRemainderPrices.on_scale h3 hl.1 hc1 hev n ζ hε1
  have hT:(1+te/τ)^6≤64:=by
    have hh:=pow_le_pow_left₀ (add_nonneg zero_le_one hAge.1) (by linarith only [hAge.2]:1+te/τ≤2) 6
    norm_num at hh
    exact hh
  have hupper:W*J*(1+te/τ)^6*WeightedUpperGradientEnvelope.cost q L E n≤Cp*(ζ+3*P):=by
    apply (mul_le_mul_of_nonneg_left hprices.2.1 (by positivity : 0≤W*J*(1+te/τ)^6)).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity:0≤ζ+3*P)
    exact (mul_le_mul_of_nonneg_left hT (mul_nonneg hW.le hJ.le)).trans_eq (mul_comm ..)
  obtain ⟨_,hmodel⟩:=proj hg hzero hn gap hd hS hend hc hat θ
  have hNon:=point hg hzero hn hd hS.le hend hc Φ hat.1 θ hθ
  have hR:ContinuousOn R (Icc (0:ℝ) S):=(BootstrapUpperSamplingContinuity.on_prefix hg hl.1 hl.2 hK16 hu hδ he.1 hS.le hend hc hat.1 θ).2.1
  have hw:ContinuousOn (weight a) (Icc (0:ℝ) S):=(((intervalIntegrable_iff_integrableOn_Icc_of_le hS.le).mpr hi).absolutelyContinuousOnInterval_intervalIntegral
    (by simp)).continuousOn.mono Icc_subset_uIcc |>.neg.rexp
  have hEC:ContinuousOn (fun s=>|R s|/ε) (Icc (0:ℝ) S):=hR.abs.div_const ε
  have hWI:IntegrableOn (fun s=>weight a s*(|R s|/ε)) (Icc 0 S):=(hw.mul hEC).integrableOn_compact isCompact_Icc
  have hId (s:ℝ):R s=Nl s+ε*(sig s-f s):=by
    dsimp only [R,Nl,sig,p,ε,f,ActualReceiverInnerForcing.inner,ActualReceiverInnerForcing.upperDifference,
      nonlinearRemainder,MovingReceiverProjection.signal,PhysicalUpperExpandingProjectionC1.affineU]
    rw [mul_sub,mul_div_cancel₀ _ hε.ne'];ring
  have hPt (s:ℝ) (hs:s∈Icc (0:ℝ) S):|R s|/ε≤g s+|sig s-f s|:=by
    rw [hId]
    have hsum:=div_le_div_of_nonneg_right (abs_add_le (Nl s) (ε*(sig s-f s))) hε.le
    rw [add_div,abs_mul,abs_of_pos hε,mul_div_cancel_left₀ _ hε.ne'] at hsum
    exact hsum.trans (add_le_add (hNon s hs) le_rfl)
  have hGI:=(intervalIntegrable_iff_integrableOn_Icc_of_le hS.le).mpr hG.2.2.1
  have hFI:=(intervalIntegrable_iff_integrableOn_Icc_of_le hS.le).mpr hmodel.2.2.1
  have hI:=intervalIntegral.integral_mono_on hS.le ((intervalIntegrable_iff_integrableOn_Icc_of_le hS.le).mpr hWI)
    (hGI.add hFI) (fun s hs=>(mul_le_mul_of_nonneg_left (hPt s hs) (Real.exp_pos _).le).trans_eq (mul_add _ _ _))
  rw [intervalIntegral.integral_add hGI hFI] at hI
  refine ⟨hEC,hEC.integrableOn_compact isCompact_Icc,hWI,?_⟩
  have hmod:=hmodel.2.2.2.trans (mul_le_mul_of_nonneg_left hprices.1 hJp)
  have hsum:=hI.trans (add_le_add (hG.2.2.2.trans hupper) hmod)
  exact hsum.trans_eq (by change Cp*(ζ+3*P)+Jp*(2*P)=Cp*ζ+Cr*P;dsimp only [Cr];ring)

end EulerLean.Patch.BootstrapMeasuredInnerPrice
