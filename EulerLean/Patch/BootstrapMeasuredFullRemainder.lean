import EulerLean.Patch.BootstrapMeasuredInnerIntegral
import EulerLean.Patch.BootstrapPrescribedAdjacentCenters
import EulerLean.Patch.BootstrapMeasuredSectionAmplitude
import EulerLean.Patch.BootstrapComparisonIntegral
import EulerLean.Patch.OriginalMaterialReceiverRemainder

/-! The full signed residual from (5.22) on the same chosen paths as the measured
receiver equation. Its normalized absolute integral on every stopped subinterval
costs a fixed multiple of the measured discrepancy plus an arbitrarily small error. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapMeasuredFullRemainder
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapOutgoingPairReference BootstrapRegimeComparison BootstrapChartMaterial SourceNormalizationJetsC1
open CurrentWeightedDifferenceIntegral ReceiverFineWeightedIntegral BootstrapScatteringDirection ReceiverMaterialSupremum
open HierarchyQuietSelectedLowerCoordinateC1
open BootstrapCoarserGraphHistory (Parameters)
open private absolute_sum from EulerLean.Patch.OriginalMaterialReceiverRemainder

theorem eventually_on_prefix {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    ∃K:Parameters,K.valid κ ∧ ∀{q:ℝ},3≤q →
      ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C → 1024≤C.Kout →
      2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      ∃Cz>0,∀(B:BootstrapRegimeComparison.Constants),B.admissible → C.cstar=1/8 → B.κ=κ → B.Λ=K.Λ →
      ∀tol>0,∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te S:ℝ} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → n<N → BootstrapOriginalAdjacentLine.InitialGap h n →
      outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S → let T:=time te (tau q L n) S
      T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
      (∀s∈Icc (0:ℝ) S,At C B h n Φ G te (time te (tau q L n) s)) →
      ∀θ:ℝ,Circle.exp θ=turn h (n+1) te →
      let W:=weight (nativeRate h n te)
      let R:=BootstrapMeasuredSectionAmplitude.residual h r n te θ Φ
      let ζ:=error h r (n+1) te (turn h (n+1) te)
      IntegrableOn (fun s=>W s*|R s|) (Icc 0 S) ∧
        ∀v∈Icc (0:ℝ) S,(∫s in 0..v,W s*|R s|)/epsilon q L n≤Cz*ζ+tol := by
  obtain ⟨K,hK,comparison⟩:=BootstrapComparisonIntegral.eventually_on_prefix_of_zero hκ hκmax
  refine ⟨K,hK,?_⟩
  intro q h3 C r hr hOut hu hδ ha hk
  obtain ⟨Cz,hCz,hInner⟩:=BootstrapMeasuredInnerIntegral.eventually_on_prefix h3 hr hOut hu hδ ha hk
  obtain ⟨M,hM,hPaths⟩:=BootstrapMeasuredChartPaths.eventually_paths h3 C hr.1 hu hδ
  have h16:16≤C.Kout:=by linarith only [hOut]
  refine ⟨Cz,hCz,?_⟩
  intro B hB hcs hκeq hΛ tol htol
  let b:=1+2*B.Cw
  let v:=tol/(2*b)
  have hB0:0<B.Cw:=hB.1.trans hB.2.1
  have hb:0<b:=by dsimp only [b];positivity
  have hv:0<v:=div_pos htol (mul_pos (by norm_num) hb)
  filter_upwards [comparison h3 C B hr.1 hB hcs h16 hu hδ ha hk hκeq hΛ v hv,
    hInner B hB (tol/2) (half_pos htol),hPaths,eventually_scale_admissible h3] with L cmp inner paths hl
  intro N n hq h H te S Φ G hg hzero hn gap hd hS
  dsimp only
  intro hend hc hats θ hθ
  let τ:=tau q L n
  let ε:=epsilon q L n
  let a:=nativeRate h n te
  let μ:=canonicalTags h
  let φ:=Φ (Fin.last n)
  let ζ:=error h r (n+1) te (turn h (n+1) te)
  let X:=MaterialReceiverExpandingEquation.comparison q L te n (fun m=>(h.evolution m).vorticity) μ φ
  let Y:=ActualReceiverInnerForcing.inner q L te N n μ φ (normalizedShift r) θ (φ 0)
  let EU:=(errors ε (components q L B.κ B.Λ te S n (tags h) Φ G (rate h te n Φ))).1
  have hζ:0≤ζ:=(norm_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hat:=hats S ⟨hS,le_rfl⟩
  have he:=BootstrapOutgoingPairGeometry.entry_mem hg (Nat.succ_le_of_lt hn) hd
  have hNorm:(time te (tau q L n) S-te)/tau q L n=S:=by
    change (te+τ*S-te)/τ=S
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (tau_pos q L n).ne']
  have hEU:EU≤2*B.Cw:=by simpa only [hNorm] using hat.2.2.2.2.2.2.1
  have hcmp:=cmp hg hzero n hn Φ G te S hd hS hend hc hats
  have hX:(∫s in 0..S,weight a s*|X s|)/ε≤tol/2:=by
    have hh:1+EU≤b:=by dsimp only [b];linarith only [hEU]
    calc
      _≤v*(1+EU):=hcmp.2 S ⟨hS,le_rfl⟩
      _≤v*b:=mul_le_mul_of_nonneg_left hh hv.le
      _=tol/2:=by dsimp only [v];field_simp [hb.ne']
  have hY:(∫s in 0..S,weight a s*(|Y s|/ε))≤Cz*ζ+tol/2:=by
    rcases hS.eq_or_lt with heq|hpos
    · subst S
      rw [intervalIntegral.integral_same]
      exact add_nonneg (mul_nonneg hCz.le hζ) (half_pos htol).le
    · exact (inner hg hzero hn gap hd hpos hend hc hat θ hθ).2.2.2
  have hi:IntegrableOn a (Icc 0 S):=(paths hg hn he.1 hS hend hc hat).2.1
  have hw:ContinuousOn (weight a) (Icc (0:ℝ) S):=(((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hi).absolutelyContinuousOnInterval_intervalIntegral
    (by simp)).continuousOn.mono Icc_subset_uIcc |>.neg.rexp
  have cont:=BootstrapUpperSamplingContinuity.on_prefix hg hl.1 hl.2 h16 hu hδ he.1 hS hend hc hat.1 θ
  obtain ⟨hI,hs⟩:=absolute_sum hS (epsilon_pos (L_pos_of_log_eight_le hl.1) q n) hw cont.2.2
    (cont.2.1.integrableOn_compact isCompact_Icc) hX hY
  exact ⟨hI,fun s hmem=>(hs s hmem).trans_eq (by ring)⟩

end EulerLean.Patch.BootstrapMeasuredFullRemainder
