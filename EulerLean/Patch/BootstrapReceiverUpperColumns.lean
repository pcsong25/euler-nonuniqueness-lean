import EulerLean.Patch.BootstrapSharpImpulseRow
import EulerLean.Patch.ReceiverFineResidualPrice
import EulerLean.Patch.SelectedFineOwnUpperRemainderC1

/-! The upper-source shape projection and the lifted-phase projection in (5.21).
Both are sampled at their own physical four-centroid configuration. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapReceiverUpperColumns
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open SelectedFineUpperOffsetAffineHelper ActivatedLargerObserverTailBounds ReceiverFineResidualPrice
open private upper_remainders_at from EulerLean.Patch.SelectedFineOwnUpperRemainderC1

theorem eventually_on_chart {q:ℝ} (h3:3≤q) {C:BootstrapRegimeGeometry.Constants} {r:Reference} (hr:r.valid C)
    (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) :
    ∃U≥(1:ℝ),∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {B:BootstrapRegimeComparison.Constants}
      {H T t:ℝ} {Φ:Phases n},Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → n≤N →
      T∈Icc (0:ℝ) H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T → PhaseData h n Φ T → t∈Icc (0:ℝ) T →
      let Ω:=fun b=>(h.evolution b).vorticity
      let μ:=canonicalTags h
      ‖(shapeTerms q L t n N Ω μ Φ).2‖+|(phaseTerms q L t n N Ω μ Φ).2|≤
        U*epsilon q L n*(1+t/tau q L n)^4 := by
  obtain ⟨Cs,hCs,Cp,hCp,hupper⟩:=upper_remainders_at
  let Ct:=BootstrapCoarserSourceWeights.coefficient C r
  have hCt:0<Ct:=BootstrapCoarserSourceWeights.positive C r
  let U:=1+(Cs+Cp)*Ct
  have hU:1≤U:=by dsimp only [U];linarith only [mul_nonneg (add_nonneg hCs.le hCp.le) hCt.le]
  refine ⟨U,hU,?_⟩
  filter_upwards [BootstrapChartMaterial.eventually_chart_margins (r:=1/2) h3 (le_rfl:(0:ℝ)≤0) hr.1.1
    (by norm_num)] with L hl
  intro N n hq h B H T t Φ hg hz hn hT hc hΦ ht
  let μ:=canonicalTags h
  let Ω:=fun b:Fin 2=>(h.evolution b).vorticity
  let Z:=fun b=>reference h b t
  let τ:=tau q L n
  let M:=fun b=>tailWeight q L t N n (μ b)
  let age:=t/τ
  have htH:t∈Icc (0:ℝ) H:=⟨ht.1,ht.2.trans hT.2⟩
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,htH.2.trans hg.2.2.choose_spec.2.1.1.2⟩
  have flow (b:Fin 2):=on_unit h h3 b
  have rows:=(BootstrapNativeParameterJets.on_chart hg hl.1 hl.2.1 hu hδ hT hc hΦ).1
  have hp (b:Fin 2):=(rows (Fin.last n) t ht b).2
  have hsize:2*d q L n≤C.δloc*R L n:=by linarith only [hl.2.2.2 n]
  have hTaylor:=fine_upper_offset_from_original hl.1 hr.1.1.le hr.1.2.1.le n (fun _=>N) (fun _=>hn)
    (fun _=>1) Ω _ _ (fun m=>(flow m).1) μ (initial h) (fun m j _ i=>((flow m).2.2 j i).1)
    (fun m j _ i=>(disk_properties h m j i).1 1) (fun m j _ i=>(disk_properties h m j i).1 ⊤)
    (fun m j _ i=>Eventually.of_forall (disk_properties h m j i).2.1) (fun m j _ i=>(disk_properties h m j i).2.2.1)
    t (fun _=>ht1) Z (fun m j hj i=>BootstrapChartMaterial.macro_carrier hg m htH hj i) hsize (Φ (Fin.last n))
    (fun m=>(hp m).1) (fun m=>(hp m).2.1) (fun m=>(hp m).2.2)
  obtain ⟨_,_,hS,hP⟩:=hupper q L C.δloc t n N μ Z (Φ (Fin.last n)) hTaylor (fun b=>⟨(hp b).1,(hp b).2.1⟩)
  change ‖(shapeTerms q L t n N Ω μ Φ).2‖≤Cs*(M 1+M 0) at hS
  change |(phaseTerms q L t n N Ω μ Φ).2|≤Cp*(M 1+M 0) at hP
  have htail:=BootstrapCoarserSourceWeights.both_histories_of_zero hg hz hu hδ ha hk hl.1 hl.2.1 htH n
  have hB:M 1+M 0≤Ct*epsilon q L n*(1+age)^2:=by
    rw [add_comm (M 1) (M 0)]
    simpa only [M,tailWeight,ActualCoarseAlignedCenterPreliminaryPayment.tail,Fin.sum_univ_two]
      using htail
  have hε:=epsilon_pos (L_pos_of_log_eight_le hl.1) q n
  have h1:1≤1+age:=le_add_of_nonneg_right (div_nonneg ht.1 (tau_pos q L n).le)
  have hpow:(1+age)^2≤(1+age)^4:=pow_le_pow_right₀ h1 (by decide)
  have hsum:=(add_le_add hS hP).trans_eq (add_mul _ _ _).symm
  calc
    _≤(Cs+Cp)*(Ct*epsilon q L n*(1+age)^2):=hsum.trans (mul_le_mul_of_nonneg_left hB (add_nonneg hCs.le hCp.le))
    _=((Cs+Cp)*Ct*epsilon q L n)*(1+age)^2:=by ring
    _≤U*epsilon q L n*(1+age)^4:=mul_le_mul (mul_le_mul_of_nonneg_right (by dsimp only [U];linarith) hε.le)
      hpow (sq_nonneg _) (mul_nonneg (zero_le_one.trans hU) hε.le)

end EulerLean.Patch.BootstrapReceiverUpperColumns
