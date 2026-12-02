import EulerLean.Patch.BootstrapPresectionTail
import EulerLean.Patch.BootstrapPresectionClock
import EulerLean.Patch.BootstrapSharpImpulseRow
import EulerLean.Patch.SelectedFineOwnUpperRemainderC1
import EulerLean.Patch.ReceiverFineResidualPrice

/-! The true upper shape and real-phase projections before the donor entry.
Each is sampled at its own material mean on the original physical clock. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPresectionColumns
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open SelectedFineUpperOffsetAffineHelper ActivatedLargerObserverTailBounds HierarchyQuietSelectedNeutralUpperC1
open PresectionComparisonClock ReceiverFineResidualPrice
open private upper_remainders_at from EulerLean.Patch.SelectedFineOwnUpperRemainderC1
open scoped Topology ENNReal

theorem eventually_on_entry {q:ℝ} (h3:3≤q) {C:BootstrapRegimeGeometry.Constants} {r:Reference}
    (hr:r.valid C) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) :
    ∃A≥(1:ℝ),∀ᶠ L:ℝ in atTop,∀{H te t:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
      {B:BootstrapRegimeComparison.Constants} {Φ:Phases n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → n<N →
      outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → PhaseData h n Φ te →
      t∈Icc (0:ℝ) te → t/tau q L n≤1 →
      let μ:=canonicalTags h
      let Ω:=fun mode=>(h.evolution mode).vorticity
      let Z:=fun mode=>reference h mode t
      let f:=epsilon q L n*source q L n (t/tau q L n)
      FineUpperOffsetData q L C.δloc n (fun _=>N) μ t Z (Φ (Fin.last n)) ∧
      tailWeight q L t N n (μ 0)+tailWeight q L t N n (μ 1)≤A*f ∧
      ‖(shapeTerms q L t n N Ω μ Φ).2‖+|(phaseTerms q L t n N Ω μ Φ).2|≤A*f := by
  obtain ⟨Cs,hCs,Cp,hCp,hupper⟩:=upper_remainders_at
  let U:=BootstrapPresectionTail.coefficient C r
  let A:=1+(1+Cs+Cp)*(2*U)
  have hCB:0≤BootstrapDonorCost.coefficient C r:=(BootstrapDonorCost.coefficient_pos C r).le
  have hU:0≤U:=by
    dsimp only [U,BootstrapPresectionTail.coefficient,BootstrapDonorTails.impulseCoefficient]
    positivity
  have hA:1≤A:=by dsimp only [A];nlinarith only [mul_nonneg (show 0≤1+Cs+Cp by linarith) (show 0≤2*U by positivity)]
  refine ⟨A,hA,?_⟩
  filter_upwards [BootstrapChartMaterial.eventually_chart_margins (r:=1/2) h3 (le_rfl:(0:ℝ)≤0) hr.1.1
    (by norm_num)] with L hl
  intro H te t N n hq h B Φ hg hz hn hd hΦ ht hs
  let μ:=canonicalTags h
  let Ω:=fun b:Fin 2=>(h.evolution b).vorticity
  let Z:=fun b:Fin 2=>reference h b t
  let f:=epsilon q L n*source q L n (t/tau q L n)
  obtain ⟨hte,hc,_⟩:=BootstrapPresectionClock.schedule hg hl.1 hn hd
  have htH:t∈Icc (0:ℝ) H:=⟨ht.1,ht.2.trans hte.2⟩
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,htH.2.trans hg.2.2.choose_spec.2.1.1.2⟩
  have hflow (b:Fin 2):=on_unit h h3 b
  have hrow:=(BootstrapNativeParameterJets.on_chart hg hl.1 hl.2.1 hu hδ hte hc hΦ).1
  have hpar (m:Fin 2):=(hrow (Fin.last n) t ht m).2
  have hsize:2*d q L n≤C.δloc*R L n:=by linarith only [hl.2.2.2 n]
  have hTaylor:=fine_upper_offset_from_original hl.1 hr.1.1.le hr.1.2.1.le n (fun _=>N) (fun _=>hn.le)
    (fun _=>1) Ω _ _ (fun m=>(hflow m).1) μ (initial h) (fun m j _ i=>((hflow m).2.2 j i).1)
    (fun m j _ i=>(disk_properties h m j i).1 1) (fun m j _ i=>(disk_properties h m j i).1 ⊤)
    (fun m j _ i=>Eventually.of_forall (disk_properties h m j i).2.1) (fun m j _ i=>(disk_properties h m j i).2.2.1)
    t (fun _=>ht1) Z (fun m j hj i=>BootstrapChartMaterial.macro_carrier hg m htH hj i) hsize (Φ (Fin.last n))
    (fun m=>(hpar m).1) (fun m=>(hpar m).2.1) (fun m=>(hpar m).2.2)
  have hcost (b:Fin 2):tailWeight q L t N n (μ b)≤U*f:=
    (BootstrapPresectionTail.fields hg hz hu hδ ha hk hl.1 hl.2.1 hn hd ht hs b).1
  have hf:0≤f:=mul_nonneg (epsilon_pos (L_pos_of_log_eight_le hl.1) q n).le
    ((timeRatio_pos q L n).le.trans (prices h3 hl.1 ⟨div_nonneg ht.1 (tau_pos q L n).le,hs⟩ n).2.2.2)
  let M:=fun b=>tailWeight q L t N n (μ b)
  have hB:M 1+M 0≤2*U*f:=by linarith only [hcost 1,hcost 0]
  have hA1:2*U≤A:=by dsimp only [A];nlinarith only [mul_nonneg (add_nonneg hCs.le hCp.le) hU]
  obtain ⟨_,_,hS,hP⟩:=hupper q L C.δloc t n N μ Z (Φ (Fin.last n)) hTaylor
    (fun m=>⟨(hpar m).1,(hpar m).2.1⟩)
  dsimp only
  refine ⟨hTaylor,((add_comm (M 0) (M 1)).le.trans hB).trans (mul_le_mul_of_nonneg_right hA1 hf),?_⟩
  change ‖(shapeTerms q L t n N Ω μ Φ).2‖≤Cs*(M 1+M 0) at hS
  change |(phaseTerms q L t n N Ω μ Φ).2|≤Cp*(M 1+M 0) at hP
  change ‖(shapeTerms q L t n N Ω μ Φ).2‖+|(phaseTerms q L t n N Ω μ Φ).2|≤A*f
  dsimp only [A]
  nlinarith only [hS,hP,mul_le_mul_of_nonneg_left hB hCs.le,mul_le_mul_of_nonneg_left hB hCp.le,
    mul_nonneg hU hf,hf]

end EulerLean.Patch.BootstrapPresectionColumns
