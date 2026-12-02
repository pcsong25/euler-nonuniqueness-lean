import EulerLean.Patch.BootstrapNativeParameterJets
import EulerLean.Patch.ActualCoarseParameterDifferenceIntegral
import EulerLean.Patch.SelectedFinePhaseComparisonC1

/-! The coarser real phase differential, split into common larger sources,
the active configuration and the entire upper tail, on the fine physical clock. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoarserPhaseRate
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField ClusterCorrectedTransport
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchyNormalizedRemoteSplit HierarchyCommonObserverRemoteSplit ActualCoarseParameterDifferenceIntegral
open private fine_phase_jet_at from EulerLean.Patch.SelectedFinePhaseComparisonC1
open private common_phase_split from EulerLean.Patch.HierarchyQuietSelectedCoarseComparisonC1

theorem on_chart {q L H T:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
    {C:BootstrapRegimeGeometry.Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    (hg:Regime C B r h H) (hL:Real.log 8≤L) (hscale:Real.log 2≤3*alpha q*L)
    (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hT:T∈Icc (0:ℝ) H)
    (hc:inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T) {Φ:Phases n} (hΦ:PhaseData h n Φ T)
    (j:Fin n) {t te s:ℝ} (ht:t∈Ioo (0:ℝ) T) (hObs:time te (tau q L n) s=t) :
    let Ω:=fun mode=>(h.evolution mode).vorticity
    let μ:=canonicalTags h
    let φ:=Φ j.castSucc
    let F:=coupledRhs q L t j n N Ω μ φ
    HasDerivAt (fun z=>φ 1 (time te (tau q L n) z)-φ 0 (time te (tau q L n) z))
      ((tau q L n/tau q L j)*F.2.1) s := by
  let τ:=tau q L j
  let d:=Scales.d q L j
  let u:=t/τ
  let ρ:=tau q L n/τ
  let Ω:=fun mode:Fin 2=>(h.evolution mode).vorticity
  let μ:=canonicalTags h
  let φ:=Φ j.castSucc
  let p:=fun mode=>actualParameters q L (μ mode) j (φ mode) t
  let ν:=fun mode=>SourceNormalizationExteriorC1.components 0 τ d (μ mode j)
  let y:=fun mode z i=>ClusterCorrectedTransport.centers (ν mode) i z
  let m:=fun mode=>Vortex.centroid (y mode u 0) (y mode u 1) (y mode u 2) (y mode u 3)
  let P:=fun mode V=>SourcePhaseProjection.projected (p mode) (HierarchyNormalizedRemoteSplit.centered 0 τ d V u (m mode))
  let lo:=fun mode=>P mode (lower q L j strength (μ mode))
  let up:=fun mode=>P mode (upper q L N j strength (μ mode))
  let co:=fun mode=>P mode (commonLower q L n j strength (μ mode))
  let nth:=fun mode=>P mode (fun z x=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ mode k i z) n x)
  let tail:=fun mode=>P mode (upper q L N n strength (μ mode))
  let e:=fun mode i=>deriv (TransportMoment.centroid (ν mode i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (ClusterCorrectedTransport.centers (ν mode))
      (ClusterVarianceDynamics.exteriorField strength (ν mode) (velocity 0 τ d (fun t=>canonicalVelocity (Ω mode t)))) u i
  let rq:=SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0)
  let rp:=HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0)
  let cols:=SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1*((p 1).1.1-(p 0).1.1)+
    SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1*((p 1).1.2.1-(p 0).1.2.1)+
    SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1*((p 1).1.2.2-(p 0).1.2.2)
  let R:=cols+(rq+(lo 1-lo 0)+(up 1-up 0)+rp)
  let f:=fun z=>φ 1 (time 0 τ z)-φ 0 (time 0 τ z)
  let ι:Fin (j.val+1)→Fin (n+1):=fun k=>⟨k,k.isLt.trans_le (Nat.succ_le_succ j.isLt.le)⟩
  let Ψ:Phases j:=fun k=>Φ (ι k)
  have hΨ:PhaseData h j Ψ T:=fun k mode=>hΦ (ι k) mode
  have hJ:=BootstrapCoarserCharts.charts_on_prefix hc j.isLt.le le_rfl 1
  obtain ⟨rows,_,jets⟩:=BootstrapNativeParameterJets.on_chart hg hL hscale hu hδ hT hJ hΨ
  have hτ:=tau_pos q L j
  have htime:time 0 τ u=t:=by unfold time u τ;rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have hn:=(hc.resolve_left (by decide)).1.le
  have hJrow (mode:Fin 2):=(rows (Fin.last j) t (Ioo_subset_Icc_self ht) mode).2
  have hfine:HasDerivAt f R u:=(fine_phase_jet_at (j.isLt.le.trans hn) Ω μ Ψ jets ht htime hJrow).2.2.2.1
  have hsplit (mode:Fin 2):lo mode+up mode=co mode+nth mode+tail mode:=by
    simpa only [if_pos j.isLt] using common_phase_split q L τ d u j.isLt.le hn (μ mode) (m mode) (p mode)
  have hcost:R=cols+(rq+(co 1-co 0)+(nth 1-nth 0)+(tail 1-tail 0)+rp):=by
    dsimp only [R]
    linear_combination hsplit 1-hsplit 0
  have hR:R=(coupledRhs q L t j n N Ω μ φ).2.1:=by
    rw [hcost]
    simp only [coupledRhs,cols,rq,rp,co,nth,tail,e,P,p,actualParameters,ν,y,m,φ,τ,d,u,
      if_pos j.isLt,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,
      show time 0 (tau q L j) (t/tau q L j)=t from htime]
  let clock:=fun z=>time te (tau q L n) z/τ
  have hclock:HasDerivAt clock ρ s:=by
    simpa only [clock,ρ,time,mul_one,id_eq] using (((hasDerivAt_id s).const_mul (tau q L n)).const_add te).div_const τ
  have hs:clock s=u:=by dsimp only [clock,u];rw [hObs]
  have hpath (z:ℝ):time 0 τ (clock z)=time te (tau q L n) z:=by unfold clock time;rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have hf:HasDerivAt f R (clock s):=hs ▸ hfine
  have hj:=hf.comp s hclock
  simpa only [Function.comp_def,f,hpath,hR,mul_comm] using hj

end EulerLean.Patch.BootstrapCoarserPhaseRate
