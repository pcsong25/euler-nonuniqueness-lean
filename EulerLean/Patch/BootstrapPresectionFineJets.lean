import EulerLean.Patch.BootstrapPresectionColumns
import EulerLean.Patch.BootstrapPhysicalComparison
import EulerLean.Patch.PresectionOriginalFineJets

/-! Prior to the actual adjacent outgoing section, differentiate the full
fine parameter difference and its separately normalized offset on the
original receiver clock. The two upper fields enter with their compact
adjacent and deeper moment prices from physical time zero. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPresectionFineJets
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedCoarseComparisonC1 SelectedFineTriangularWeightedRemainderHelper
open SelectedFinePhaseComparisonHelper PresectionComparisonClock ReceiverFineResidualPrice
open scoped Topology ENNReal
open private exists_coarse_internal_quadratic_payment from EulerLean.Patch.HierarchyQuietSelectedCoarseComparisonC1

theorem eventually_on_entry {q:ℝ} (h3:3≤q) {C:BootstrapRegimeGeometry.Constants} {r:Reference}
    (hr:r.valid C) (hcs:C.cstar≤1) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) {κ:ℝ} (hκ:0<κ)
    (K:BootstrapCoarserGraphHistory.Parameters) (hK:K.valid κ) :
    ∃A≥(1:ℝ),∀ᶠ L:ℝ in atTop,∀{H te s:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
      {B:BootstrapRegimeComparison.Constants} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → n<N →
      outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      PhaseData h n Φ te → BootstrapCoarserGraphHistory.Data h hκ K n te G →
      let τ:=tau q L n
      let t:=τ*s
      let μ:=canonicalTags h
      let P:=fun m u=>actualParameters q L (μ m) n (Φ (Fin.last n) m) (τ*u)
      let X:=fun u=>(positionRatio q L n)⁻¹ • ((P 1 u).2.2-(P 0 u).2.2)
      let W:=PresectionEntryDiscrepancy.size q L κ K.Λ n μ Φ G t
      t∈Ioo (0:ℝ) te → s≤1 → (∀j:Fin n,t/tau q L j≤K.τStar) →
      ∃w v,HasDerivAt (fun u=>P 1 u-P 0 u) w s ∧ HasDerivAt X v s ∧
        ‖w‖+‖v‖≤A*(W+epsilon q L n*source q L n s+(eta q L n)^2) := by
  obtain ⟨J,hJ,hchart⟩:=PresectionFineChartRate.exists_bound
  obtain ⟨Cs,hCs,hpro⟩:=BootstrapLowerGraphComparison.projections
  obtain ⟨Cf,hCf,hJac⟩:=exists_shape_jacobian_bounds
  obtain ⟨Ccentral,Cq,Cp,hcentral,hCq,hCp,hStatic⟩:=exists_coarse_internal_quadratic_payment
  obtain ⟨Cc,hCc,hconf⟩:=HierarchyQuietSelectedCoarseSlopeC1.fine_configuration_of_charts
  obtain ⟨_,_,Cscaled,_,hscaled⟩:=BootstrapQuadraticComparison.eventually_all_of_zero h3
  obtain ⟨Ct,hCt,hcols⟩:=BootstrapPresectionColumns.eventually_on_entry h3 hr hu hδ ha hk
  have hcv:=hr.1.2.2.2.2.2.2.2.2.1.le
  obtain ⟨M,hM,hres⟩:=PresectionFineSpatialResidual.exists_bound hCf.le hCs.le hCq.le hK.2.1.le hCp.le
    (zero_le_one.trans hK.1) hcv hStatic
  obtain ⟨I,hI,himp⟩:=PresectionImpulseRate.from_query (zero_le_one.trans hCt) (zero_le_one.trans hK.1)
    BootstrapQuietOffsetGrowth.coefficient_pos.le (zero_le_one.trans hCc) hcv
  let A:=J+M+Ct+2*I
  refine ⟨A,by dsimp only [A];linarith only [hJ,hM,hCt,hI],?_⟩
  filter_upwards [eventually_scale_admissible h3,hscaled,hcols,
    BootstrapFinePatchResidual.eventually_all h3 C hr.1 hcs hu hδ,BootstrapSharpImpulsePatch.eventually_on_chart h3 C hr.1]
    with L hl hscale hcols hpatch hsharp
  intro H te s N n hq h B Φ G hg hz hn hd hΦ hG
  dsimp only
  intro ht hs hclock
  let τ:=tau q L n
  let t:=τ*s
  let μ:=canonicalTags h
  let Ω:=fun m:Fin 2=>(h.evolution m).vorticity
  let Z:=fun m:Fin 2=>reference h m t
  let P:=fun m u=>actualParameters q L (μ m) n (Φ (Fin.last n) m) (τ*u)
  let X:=fun u=>(positionRatio q L n)⁻¹ • ((P 1 u).2.2-(P 0 u).2.2)
  let F:=‖P 1 s-P 0 s‖
  let E:=coordinateMaximum q L κ K.Λ μ n Φ G t
  let e:=epsilon q L n*source q L n s
  let η:=eta q L n
  let W:=PresectionEntryDiscrepancy.size q L κ K.Λ n μ Φ G t
  let V:=W+e+η^2
  have hτ:=tau_pos q L n
  have hs0:0≤s:=nonneg_of_mul_nonneg_right ht.1.le hτ
  have he:0≤e:=mul_nonneg (epsilon_pos (L_pos_of_log_eight_le hl.1) q n).le
    ((timeRatio_pos q L n).le.trans (prices h3 hl.1 ⟨hs0,hs⟩ n).2.2.2)
  have hE:0≤E:=by unfold E coordinateMaximum;positivity
  have hF:0≤F:=norm_nonneg _
  have hX:0≤‖X s‖:=norm_nonneg _
  have hmatch:W=F+‖X s‖+E:=rfl
  have hFV:F≤V:=by dsimp only [V];rw [hmatch];linarith only [hX,hE,he,sq_nonneg η]
  have hFE:F+E+η^2≤V:=by dsimp only [V];rw [hmatch];linarith only [hX,he]
  have heV:e≤V:=by dsimp only [V];rw [hmatch];linarith only [hF,hX,hE,sq_nonneg η]
  obtain ⟨hte,hc,_⟩:=BootstrapPresectionClock.schedule hg hl.1 hn hd
  have hT:t∈Icc (0:ℝ) te:=Ioo_subset_Icc_self ht
  have htH:t∈Ioo (0:ℝ) H:=⟨ht.1,ht.2.trans_le hte.2⟩
  have htime:time 0 τ s=t:=zero_add _
  have hage:t/τ=s:=mul_div_cancel_left₀ _ hτ.ne'
  obtain ⟨rows,_,jets⟩:=BootstrapNativeParameterJets.on_chart hg hl.1 hl.2 hu hδ hte hc hΦ
  have hp (b:Fin 2):=(rows (Fin.last n) t hT b).2
  have hsc:=(hscale hg hz hu hδ ha hk hte hc hΦ).2 (Fin.last n)
  obtain ⟨hcoord,hshape⟩:=hpro hg hK.1 hl.1 hl.2 hu hδ hte hc hΦ hG
  obtain ⟨hPatch,hVar⟩:=hpatch hg htH (BootstrapCoarserCharts.charts_on_prefix hc le_rfl ht.2.le 1)
  obtain ⟨hut,htail,hcol⟩:=hcols hg hz hn hd hΦ hT (hage.trans_le hs)
  rw [show t/tau q L n=s from hage] at htail hcol
  obtain ⟨_,_,_,_,_,htri,hsp⟩:=weighted_remainder_at hCf hJac hCq.le (L_pos_of_log_eight_le hl.1).le hStatic hn.le
    Ω μ Φ G jets hsc hshape hPatch ht htime hclock hp
  obtain ⟨_,_,_,_,_,hjet,hph⟩:=fine_phase_comparison_at hCp.le (L_pos_of_log_eight_le hl.1).le hStatic hn.le
    Ω μ Φ G jets hsc hshape hcoord hPatch ht htime hclock hp
  have hResidual:=hres h3 (L_pos_of_log_eight_le hl.1).le Ω μ Φ G
    (fun b=>⟨(hp b).1,(hp b).2.1⟩) hVar hsp hph
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hmean,_,_,_,_,_,_,_,_,hcentered,_⟩:=hG.1.1
  obtain ⟨v,hv,hvB⟩:=himp h3 hl.1 hl.2 hs ht Ω μ Φ G jets hmean hcentered hcoord
    (hconf q L te n μ Φ (rows (Fin.last n))) (rows (Fin.last n)) hclock hsc Z hut
    (hsharp hg hte hc) hVar htail
  have hnorm:=hchart q L te 0 s n N Ω μ Φ
  simp only [time,zero_add] at hnorm
  obtain ⟨w,hw,hwb,_⟩:=hnorm (fun b=>(hp b).1) htri hjet v hv
  let RS:=shapeTerms q L t n N Ω μ Φ
  let RP:=phaseTerms q L t n N Ω μ Φ
  change ‖w‖≤J*F+‖RS.1‖+|RP.1|+positionRatio q L n*‖v‖ at hwb
  change ‖RS.1‖+|RP.1|≤M*(F+E+η^2)+‖RS.2‖+|RP.2| at hResidual
  change ‖RS.2‖+|RP.2|≤Ct*e at hcol
  change ‖v‖≤I*V at hvB
  refine ⟨w,v,hw,hv,?_⟩
  have hp1:positionRatio q L n≤1:=(positionRatio_le_one_eighth h3 hl.1 n).trans (by norm_num)
  have hPv:=mul_le_of_le_one_left (norm_nonneg v) hp1
  change ‖w‖+‖v‖≤(J+M+Ct+2*I)*V
  nlinarith only [hwb,hResidual,hcol,hvB,hPv,mul_le_mul_of_nonneg_left hFV (zero_le_one.trans hJ),
    mul_le_mul_of_nonneg_left hFE (zero_le_one.trans hM),mul_le_mul_of_nonneg_left heV (zero_le_one.trans hCt)]

end EulerLean.Patch.BootstrapPresectionFineJets
