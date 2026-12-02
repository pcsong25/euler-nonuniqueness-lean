import EulerLean.Patch.BootstrapMeasuredInnerPrice
import EulerLean.Patch.BootstrapCommonComparisonIntegral
import EulerLean.Patch.BootstrapMeasuredSectionAmplitude
import EulerLean.Patch.OriginalMaterialReceiverRemainder

/-! Equations (5.22) and (5.23) on the same material receiver.
The ten-term coefficient controls the full signed remainder and its supremum
over all levels vanishes at the actual schedule. The donor discrepancy has a
separate fixed coefficient chosen before the comparison guards. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapQuantitativeRemainder
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapOutgoingPairReference BootstrapRegimeComparison BootstrapChartMaterial SourceNormalizationJetsC1
open CurrentWeightedDifferenceIntegral ReceiverFineWeightedIntegral BootstrapScatteringDirection ReceiverMaterialSupremum
open HierarchyQuietSelectedLowerCoordinateC1 ReceiverRemainderLedger
open scoped Topology
open private absolute_sum from EulerLean.Patch.OriginalMaterialReceiverRemainder

theorem eventually_on_prefix {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C → 1024≤C.Kout →
      2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
    ∃Cz>0,∀(B:BootstrapRegimeComparison.Constants),B.admissible → C.cstar=1/8 → B.κ=κ → B.Λ=K.Λ →
    ∃c>(0:ℝ),c≤1 ∧ ∃Cled>0,∀Cevt≥(1:ℝ),
      Tendsto (fun L:ℝ=>⨆n:ℕ,deltaAt q L c Cevt Cled 2 (B.Csched*(1+ell q L n)) n) atTop (𝓝 0) ∧
      ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te S:ℝ} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → n<N → BootstrapOriginalAdjacentLine.InitialGap h n →
      outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S → let T:=time te (tau q L n) S
      T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
      (∀s∈Icc (0:ℝ) S,At C B h n Φ G te (time te (tau q L n) s)) →
      ∀θ:ℝ,Circle.exp θ=turn h (n+1) te →
      let W:=weight (nativeRate h n te)
      let R:=BootstrapMeasuredSectionAmplitude.residual h r n te θ Φ
      let ζ:=error h r (n+1) te (turn h (n+1) te)
      let EU:=(errors (epsilon q L n) (components q L B.κ B.Λ te S n (tags h) Φ G (rate h te n Φ))).1
      let δ:=deltaAt q L c Cevt Cled 2 S n
      δ≤deltaAt q L c Cevt Cled 2 (B.Csched*(1+ell q L n)) n ∧
      IntegrableOn (fun s=>W s*|R s|) (Icc 0 S) ∧
        ∀v∈Icc (0:ℝ) S,(∫s in 0..v,W s*|R s|)/epsilon q L n≤Cz*ζ+δ*(1+EU) := by
  dsimp only
  intro q h3 C r hr hOut hu hδ ha hk
  obtain ⟨Cz,hCz,hInner⟩:=BootstrapMeasuredInnerPrice.eventually_on_prefix h3 hr hOut hu hδ ha hk
  obtain ⟨M,_,hPaths⟩:=BootstrapMeasuredChartPaths.eventually_paths h3 C hr.1 hu hδ
  have h16:16≤C.Kout:=by linarith only [hOut]
  refine ⟨Cz,hCz,?_⟩
  intro B hB hcs hκeq hΛ
  obtain ⟨c,hc,hc1,Cr,hCr,hInner⟩:=hInner B hB
  obtain ⟨D₀,hD,hCmp⟩:=BootstrapCommonComparisonIntegral.eventually_price hκ hκmax h3 C r hr B hB hcs h16 hu hδ ha hk hκeq hΛ
  let Cled:=1+2*D₀+Cr
  have hLed:0<Cled:=by dsimp only [Cled];linarith only [hD,hCr]
  have hCs:=hB.2.2.2.2.2.2.2.2.2.1.le
  refine ⟨c,hc,hc1,Cled,hLed,?_⟩
  intro Cevt hev
  refine ⟨supremum_limit h3 hc (zero_le_one.trans hev) hLed hCs 2,?_⟩
  filter_upwards [hInner,hCmp,hPaths,EarlyReceiverClock.eventually_base h3,eventually_scale_admissible h3]
    with L inner cmp paths base hl
  intro N n hq h H te S Φ G hg hzero hn gap hd hS hend hchart hats θ hθ
  let τ:=tau q L n
  let ε:=epsilon q L n
  let a:=nativeRate h n te
  let μ:=canonicalTags h
  let φ:=Φ (Fin.last n)
  let ζ:=error h r (n+1) te (turn h (n+1) te)
  let X:=MaterialReceiverExpandingEquation.comparison q L te n (fun m=>(h.evolution m).vorticity) μ φ
  let Y:=ActualReceiverInnerForcing.inner q L te N n μ φ (normalizedShift r) θ (φ 0)
  let v:=components q L B.κ B.Λ te S n (tags h) Φ G (rate h te n Φ)
  let EU:=(errors ε v).1
  let P:=terms q L c Cevt n
  let A:=(1+S)^2
  have hε:=epsilon_pos (L_pos_of_log_eight_le hl.1) q n
  have hEU:0≤EU:=mul_nonneg (inv_nonneg.mpr hε.le) v.expanding.coe_nonneg
  have hP:0≤P:=terms_nonneg (L_pos_of_log_eight_le hl.1) (zero_le_one.trans hev) n
  have hD0:0≤D₀:=zero_le_one.trans hD
  have hA:1≤A:=one_le_pow₀ (le_add_of_nonneg_right hS)
  have hA0:0≤A:=zero_le_one.trans hA
  have hζ:0≤ζ:=(norm_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hat:=hats S ⟨hS,le_rfl⟩
  have he:=BootstrapOutgoingPairGeometry.entry_mem hg (Nat.succ_le_of_lt hn) hd
  have hNorm:(time te (tau q L n) S-te)/tau q L n=S:=by
    change (te+τ*S-te)/τ=S
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (tau_pos q L n).ne']
  have hSched:S≤B.Csched*(1+ell q L n):=by
    simpa only [hNorm] using hat.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_,?_⟩
  · unfold deltaAt
    gcongr
  have hε1:epsilon q L n≤1:=(base n).2.1.trans (Real.exp_le_one_iff.mpr (by linarith only [(base n).1]))
  have hb:ReferenceBox.width q L n+(positionRatio q L n)^2+(eta q L n)^2/epsilon q L n≤2*P:=
    (ReceiverRemainderPrices.on_scale h3 hl.1 hc1 hev n ζ hε1).2.2
  have hcmp:=cmp hg hzero n hn Φ G te S hd hS hend hchart hats
  have hX:(∫s in 0..S,weight a s*|X s|)/ε≤2*D₀*(A*P*(1+EU)):=by
    apply (hcmp.2 S ⟨hS,le_rfl⟩).trans
    calc
      _ ≤ D₀*(A*(2*P))*(1+EU) := by
        unfold BootstrapCommonComparisonIntegral.cost
        gcongr
      _ = _ := by ring
  have hY:(∫s in 0..S,weight a s*(|Y s|/ε))≤Cz*ζ+Cr*P:=by
    rcases hS.eq_or_lt with heq|hpos
    · subst S
      rw [intervalIntegral.integral_same]
      exact add_nonneg (mul_nonneg hCz.le hζ) (mul_nonneg hCr hP)
    · exact (inner Cevt hev hg hzero hn gap hd hpos hend hchart hat θ hθ).2.2.2
  have hi:IntegrableOn a (Icc 0 S):=(paths hg hn he.1 hS hend hchart hat).2.1
  have hw:ContinuousOn (weight a) (Icc (0:ℝ) S):=(((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hi).absolutelyContinuousOnInterval_intervalIntegral
    (by simp)).continuousOn.mono Icc_subset_uIcc |>.neg.rexp
  have cont:=BootstrapUpperSamplingContinuity.on_prefix hg hl.1 hl.2 h16 hu hδ he.1 hS hend hchart hat.1 θ
  obtain ⟨hI,hs⟩:=absolute_sum hS hε hw cont.2.2 (cont.2.1.integrableOn_compact isCompact_Icc) hX hY
  have hE1:1≤1+EU:=le_add_of_nonneg_right hEU
  have hPP:P≤A*P*(1+EU):=(le_mul_of_one_le_left hP hA).trans
    (le_mul_of_one_le_right (mul_nonneg hA0 hP) hE1)
  refine ⟨hI,fun s hmem=>(hs s hmem).trans ?_⟩
  change 2*D₀*(A*P*(1+EU))+(Cz*ζ+Cr*P)≤Cz*ζ+(1+2*D₀+Cr)*A*P*(1+EU)
  nlinarith only [mul_le_mul_of_nonneg_left hPP hCr,mul_nonneg (mul_nonneg hA0 hP) (zero_le_one.trans hE1)]

end EulerLean.Patch.BootstrapQuantitativeRemainder
