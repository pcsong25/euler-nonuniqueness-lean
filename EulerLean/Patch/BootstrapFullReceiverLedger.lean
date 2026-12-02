import EulerLean.Patch.BootstrapQuantitativeRemainder
import EulerLean.Patch.BootstrapMeasuredWeightPrice

/-! The actual weight replacement and the full receiver residual have the same
ten-term allowance in (5.23), for every measured lift and every closed prefix. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapFullReceiverLedger
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapOutgoingPairReference BootstrapRegimeComparison BootstrapChartMaterial SourceNormalizationJetsC1
open CurrentWeightedDifferenceIntegral ReceiverFineWeightedIntegral BootstrapScatteringDirection ReceiverMaterialSupremum
open HierarchyQuietSelectedLowerCoordinateC1 ReceiverRemainderLedger ReceiverCoefficient
open scoped Topology

private theorem price_mono {q L c d Cevt:ℝ} (h3:3≤q) (hL:Real.log 8≤L) (hcd:c≤d) (hev:0≤Cevt) (n:ℕ) :
    terms q L d Cevt n≤terms q L c Cevt n ∧ (D q L n)^(-d)≤terms q L c Cevt n := by
  have hD:1≤D q L n:=(by norm_num:(1:ℝ)≤7).trans (seven_le_D h3 hL n)
  have hpow: (D q L n)^(-d)≤(D q L n)^(-c):=Real.rpow_le_rpow_of_exponent_le hD (neg_le_neg hcd)
  have hp:0≤previous q L n:=by cases n with
    | zero=>rfl
    | succ j=>exact (timeRatio_pos q L j).le
  have hL0:=L_pos_of_log_eight_le hL
  dsimp only [terms]
  constructor
  · gcongr
  · apply hpow.trans
    let Q:=radialRatio L (n+1)^(2*nu q)
    let T:=timeRatio q L n+previous q L n+Cevt*(tau q L n*h L^beta q)+Cevt*(positionRatio q L n)^2+
      (positionRatio q L n)^2+Q+radialRatio L n^(nu q-3)*Q+(eta q L (n+1))^2+(eta q L n)^2/epsilon q L n
    have hT:0≤T:=by
      dsimp only [T,Q]
      positivity [timeRatio_pos q L n,tau_pos q L n,h_pos L,radialRatio_pos L n,
        radialRatio_pos L (n+1),epsilon_pos hL0 q n]
    exact (le_add_of_nonneg_right (a:=(D q L n)^(-c)) hT).trans_eq (by dsimp only [T,Q];ring)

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
      let f:=fun ψ=>actualForcing (normalizedShift r) (timeRatio q L n) ψ
      δ≤deltaAt q L c Cevt Cled 2 (B.Csched*(1+ell q L n)) n ∧
      IntegrableOn (fun s=>W s*|R s|) (Icc 0 S) ∧
        (∀v∈Icc (0:ℝ) S,(∫s in 0..v,W s*|R s|)/epsilon q L n≤Cz*ζ+δ*(1+EU)) ∧
        ∀ψ:ℝ,let e:=fun s=>(W s-Real.exp (-lambda*s))*f ψ s
        IntegrableOn e (Icc 0 S) ∧ (∫s in 0..S,|e s|)≤δ := by
  dsimp only
  intro q h3 C r hr hOut hu hδ ha hk
  obtain ⟨Cz,hCz,full⟩:=BootstrapQuantitativeRemainder.eventually_on_prefix hκ hκmax h3 C r hr hOut hu hδ ha hk
  refine ⟨Cz,hCz,?_⟩
  intro B hB hcs hw hΛ
  obtain ⟨c₀,hc₀,hc1,D₀,hD₀,run⟩:=full B hB hcs hw hΛ
  obtain ⟨d,hd,_,J,hJ,replace⟩:=BootstrapMeasuredWeightPrice.eventually_on_prefix h3 hr
    (by linarith only [hOut]) hu hδ B hB
  let c:=min c₀ d
  let Cled:=max D₀ J
  have hc:0<c:=lt_min hc₀ hd
  have hLed:0<Cled:=hD₀.trans_le (le_max_left _ _)
  refine ⟨c,hc,(min_le_left _ _).trans hc1,Cled,hLed,?_⟩
  intro Cevt hev
  have hev0:=zero_le_one.trans hev
  have hCs:=hB.2.2.2.2.2.2.2.2.2.1.le
  refine ⟨supremum_limit h3 hc hev0 hLed hCs 2,?_⟩
  filter_upwards [(run Cevt hev).2,replace,eventually_ge_atTop (Real.log 8)] with L bounds replace hL
  intro N n hq h H te S Φ G hg hzero hn gap hit hS hend chart hats θ hθ
  let ε:=epsilon q L n
  let v:=components q L B.κ B.Λ te S n (tags h) Φ G (rate h te n Φ)
  let EU:=(errors ε v).1
  have hEU:0≤EU:=mul_nonneg (inv_nonneg.mpr (epsilon_pos (L_pos_of_log_eight_le hL) q n).le) v.expanding.coe_nonneg
  have hA:(1:ℝ)≤(1+S)^2:=one_le_pow₀ (le_add_of_nonneg_right hS)
  have hnorm:(time te (tau q L n) S-te)/tau q L n=S:=by
    unfold time
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (tau_pos q L n).ne']
  have hsched:S≤B.Csched*(1+ell q L n):=by
    simpa only [hnorm] using (hats S ⟨hS,le_rfl⟩).2.2.2.2.2.2.2.2.2.2.2.1
  have hP:=terms_nonneg (q:=q) (c:=c) (L_pos_of_log_eight_le hL) hev0 n
  have hP₀:=terms_nonneg (q:=q) (c:=c₀) (L_pos_of_log_eight_le hL) hev0 n
  have hmono:deltaAt q L c₀ Cevt D₀ 2 S n≤deltaAt q L c Cevt Cled 2 S n:=by
    unfold deltaAt
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      (price_mono h3 hL (min_le_left _ _) hev0 n).1 hP₀ (mul_nonneg hLed.le (sq_nonneg _))
  obtain ⟨_,hi,hbound⟩:=bounds hg hzero hn gap hit hS hend chart hats θ hθ
  refine ⟨?_,hi,fun s hs=>(hbound s hs).trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hmono (add_nonneg zero_le_one hEU))),?_⟩
  · unfold deltaAt
    gcongr
  intro ψ
  obtain ⟨hwI,hwB⟩:=replace hg hn hit hS hend chart ψ
  have hcoef:J≤Cled*(1+S)^2:=(le_max_right ..).trans (le_mul_of_one_le_right hLed.le hA)
  exact ⟨hwI,hwB.trans (mul_le_mul hcoef (price_mono h3 hL (min_le_right _ _) hev0 n).2
    (Real.rpow_nonneg (D_pos (L_pos_of_log_eight_le hL) q n).le _) (mul_nonneg hLed.le (sq_nonneg _)))⟩

end EulerLean.Patch.BootstrapFullReceiverLedger
