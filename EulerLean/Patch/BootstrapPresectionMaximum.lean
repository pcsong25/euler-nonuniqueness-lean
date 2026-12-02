import EulerLean.Patch.BootstrapPresectionInheritance
import EulerLean.Patch.BootstrapCoarserMaximumRate
import EulerLean.Scales.OutgoingCompanionClockBound

/-! Specialize the full finite coarser Dini maximum to the original
pre-entry interval, paying its actual upper moments with the sharper
compact adjacent donor and the separate deeper contribution. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPresectionMaximum
open Set Filter MeasureTheory Euler Vortex Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapCoarserGraphHistory SourceNormalizationJetsC1
open HierarchyQuietSelectedLowerCoordinateC1 BootstrapPresectionClock BootstrapPresectionIntegral
open PresectionComparisonClock BootstrapCoarserEnvelope BootstrapReceiverEquation ActivatedLargerObserverTailBounds
open scoped Topology
open private physical_to_observed from EulerLean.Patch.ActualCoarsePreliminaryMaximum

private theorem bound_envelope {q L E F Xi U V A:ℝ} (h3:3≤q) (hl:Real.log 8≤L) (n:ℕ)
    (hE:0≤E) (hF:0≤F) (hX:0≤Xi) (hU:0≤U) (hV:(eta q L n)^2≤V) (hA:1≤A) :
    envelope q L n E F Xi (A*U)≤(2+A)*((F+Xi+E)+U+V) := by
  have hL:0≤L:=(L_pos_of_log_eight_le hl).le
  have hout:outerRatio q L n≤1:=by
    cases n with
    | zero=>exact zero_le_one
    | succ n=>exact (div_le_one (tau_pos q L n)).mpr (HierarchyNeutralTailClock.tau_le h3 hL (Nat.le_succ n))
  have hclock:=OutgoingCompanionClockBound.bound h3 hL n
  have hp:positionRatio q L n≤1:=(positionRatio_le_one_eighth h3 hl n).trans (by norm_num)
  have hcost:=mul_le_mul_of_nonneg_right (add_le_add hout hclock.2) hE
  have hfin:=mul_le_mul_of_nonneg_right (show (positionRatio q L n)^3≤1 from pow_le_one₀ (positionRatio_pos q L n).le hp) hF
  have hxis:=mul_le_mul_of_nonneg_right (show (positionRatio q L n)^2≤1 from pow_le_one₀ (positionRatio_pos q L n).le hp) hX
  unfold envelope
  nlinarith only [hcost,hfin,hxis,mul_nonneg (zero_le_one.trans hA) (add_nonneg (add_nonneg hF hX) hE),
    mul_nonneg (zero_le_one.trans hA) ((sq_nonneg _).trans hV),hU,hV,sq_nonneg (eta q L n),hF,hX]

theorem eventually_slope {q:ℝ} (h3:3≤q) {C:BootstrapRegimeGeometry.Constants} {r:Reference}
    (hr:r.valid C) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) {κ:ℝ} (hκ:0<κ)
    (K:Parameters) (hK:K.valid κ) :
    ∃D≥(0:ℝ),∀ᶠ L:ℝ in atTop,∀{H te:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → n<N →
      outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      PhaseData h n Φ te → Data h hκ K n te G → CoarseSlope h κ K.Λ D n Φ G te := by
  obtain ⟨M,hM,hmax⟩:=BootstrapCoarserMaximumRate.eventually_on_prefix
  obtain ⟨A,hA,hcol⟩:=BootstrapPresectionColumns.eventually_on_entry h3 hr hu hδ ha hk
  let m:=M K C.Crot
  have hm:0≤m:=zero_le_one.trans (hM ..)
  have hCs:=add_nonneg hB.2.2.2.2.2.2.2.2.2.1.le hr.1.2.2.2.2.2.2.2.1.le
  refine ⟨m*(2+A),mul_nonneg hm (by linarith only [hA]),?_⟩
  filter_upwards [eventually_scale_admissible h3,hcol,hmax h3 C hr.1,
    SourceComparisonShortClock.eventually_finite_schedule h3 hCs zero_lt_one,
    BootstrapCoarserClock.eventually_short h3 C B hCs hK.2.2.2.2.2.2.2.2.1] with L hl hcols hmaxi hshort hcoarse
  intro H te N n hq h Φ G hg hz hn hd hΦ hG s hs
  let τ:=tau q L n
  let t:=τ*s
  let μ:=canonicalTags h
  let E:=coordinateMaximum q L κ K.Λ μ n Φ G
  let P:=fun b=>actualParameters q L (μ b) n (Φ (Fin.last n) b) t
  let F:=‖P 1-P 0‖
  let Xi:=‖(positionRatio q L n)⁻¹ • ((P 1).2.2-(P 0).2.2)‖
  let U:=epsilon q L n*source q L n s
  let V:=(eta q L n)^2
  let W:=PresectionEntryDiscrepancy.size q L κ K.Λ n μ Φ G t
  have hτ:=tau_pos q L n
  obtain ⟨hte,hc,hSched⟩:=schedule hg hl.1 hn hd
  have hS:=hshort.2.2 n (n+1) N (Nat.lt_succ_self n) te hte.1 hSched
  have hs1: s≤1:=(hs.2.trans hS).le
  have ht:t∈Ioo (0:ℝ) te:=⟨mul_pos hτ hs.1,by simpa only [t,τ,mul_comm (tau q L n)] using (lt_div_iff₀ hτ).mp hs.2⟩
  have hts:t/τ=s:=by dsimp only [t];exact mul_div_cancel_left₀ s hτ.ne'
  have hoff (j:Fin n):te/tau q L j≤K.τStar:=(hcoarse hg hte hc j j.isLt te ⟨hte.1,le_rfl⟩).le
  have hU:0≤U:=mul_nonneg (epsilon_pos (L_pos_of_log_eight_le hl.1) q n).le
    ((timeRatio_pos q L n).le.trans (prices h3 hl.1 ⟨hs.1.le,hs1⟩ n).2.2.2)
  have hsum:ActualCoarseAlignedCenterPreliminaryPayment.tail q L t (fun _=>N) n μ 16 96≤A*U:=by
    have hc:=(hcols hg hz hn hd hΦ ⟨ht.1.le,ht.2.le⟩ (hts.le.trans hs1)).2.1
    simpa only [ActualCoarseAlignedCenterPreliminaryPayment.tail,Fin.sum_univ_two,tailWeight,U,←hts] using hc
  have hp:=hmaxi hg hz hK hu hδ ha hk hte hc hΦ hG hoff t ht (A*U) (mul_nonneg (zero_le_one.trans hA) hU) hsum
  have hE:0≤E t:=by unfold E coordinateMaximum;positivity
  have hpay:envelope q L n (E t) F Xi (A*U)≤(2+A)*(W+U+V):=
    bound_envelope h3 hl.1 n hE (norm_nonneg _) (norm_nonneg _) hU le_rfl hA
  have hPay:=mul_le_mul_of_nonneg_left hpay hm
  intro δ hδ'
  have hder (e:ℝ) (he:0<e):∀ᶠv:ℝ in 𝓝[>] 0,
      (E (time 0 τ s+v)-E (time 0 τ s))/v≤(m*envelope q L n (E t) F Xi (A*U))/τ+e:=by
    simpa only [time,zero_add,t,τ,E,P,F,Xi,m,μ,Prod.snd_sub] using hp e he
  have hobs:=physical_to_observed hτ hder δ hδ'
  filter_upwards [hobs] with v hv
  change (E (τ*(s+v))-E t)/v≤m*(2+A)*(W+U+V)+δ
  apply (show (E (τ*(s+v))-E t)/v≤m*envelope q L n (E t) F Xi (A*U)+δ by simpa only [time,zero_add,t] using hv).trans
  exact add_le_add (hPay.trans_eq (mul_assoc ..).symm) le_rfl

theorem eventually_inherited {q:ℝ} (h3:3≤q) {C:BootstrapRegimeGeometry.Constants} {r:Reference}
    (hr:r.valid C) (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (hcs:C.cstar=1/8)
    (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout)
    {tol:ℝ} (htol:0<tol) :
    ∀ᶠ L:ℝ in atTop,∀{H te:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → BootstrapOriginalLowerData.Matching h n → n<N →
      outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → |physical h n te 0|/epsilon q L n≤tol := by
  obtain ⟨K,hK,hpre⟩:=BootstrapPresectionInheritance.from_coarse_row (κ:=1/4) (by norm_num) le_rfl
  obtain ⟨D,hD,hpaid⟩:=eventually_slope h3 hr hu hδ ha hk B hB (κ:=1/4) (by norm_num) K hK
  filter_upwards [hpre h3 hr B hB hcs hu hδ ha hk D hD tol htol,hpaid] with L hint hsl
  intro H te N n hq h hg hz hm hn hd
  exact hint hg hz hm hn hd (fun _ _ _ hΦ hG=>hsl hg hz hn hd hΦ hG)

end EulerLean.Patch.BootstrapPresectionMaximum
