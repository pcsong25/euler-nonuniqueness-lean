import EulerLean.Patch.BootstrapCoarserPhaseRate
import EulerLean.Patch.BootstrapCoarserGraphHistory

/-! The actual coarser parameter vector on the receiver's clock. Its shape,
real phase and offset have the same common, active, upper and patch terms. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoarserVectorJet
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField ClusterCorrectedTransport
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapCoarserGraphHistory HierarchyQuietSelectedLowerCoordinateC1
open SourceNormalizationJetsC1 HierarchyQuietSelectedCoarseComparisonC1
open ActualCoarseParameterDifferenceIntegral FullChartSmooth HierarchyCommonObserverRemoteSplit
open CanonicalSpatialRescaling CorrectedEnergyStatic HierarchyNormalizedRemoteSplit
open scoped ENNReal Topology
open private coarse_geometry_at observed_shape_at observed_offset_at from EulerLean.Patch.HierarchyQuietSelectedCoarseComparisonC1

theorem eventually_on_prefix {q:ℝ} (h3:3≤q) (C:BootstrapRegimeGeometry.Constants) (hC:C.positive) :
    ∀ᶠ L:ℝ in atTop,∀{H T κ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {hκ:0<κ}
      {K:BootstrapCoarserGraphHistory.Parameters} {B:BootstrapRegimeComparison.Constants} {r:Reference} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → 2*C.hStar≤1/16 → C.δstar≤1/16 → T∈Icc (0:ℝ) H →
      inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T → PhaseData h n Φ T → Data h hκ K n T G →
      ∀j:Fin n,∀t∈Ioo (0:ℝ) T,t/tau q L j≤K.τStar → ∀te s,time te (tau q L n) s=t →
      ObservedFullData q L t te s j n N (fun mode=>(h.evolution mode).vorticity) (canonicalTags h) (Φ j.castSucc) := by
  filter_upwards [eventually_scale_admissible h3,ConcentricMarginParameters.eventually_margin hC.1 1,
    SourceEtaSmall.eventually_all_small h3 (by norm_num:(0:ℝ)<1/256)] with L hl hm hη
  intro H T κ N n hq h hκ K B r Φ G hg hu hδ hT hc hΦ hG j t ht hclock te s hObs
  let μ:=canonicalTags h
  let Ω:=fun mode:Fin 2=>(h.evolution mode).vorticity
  let φ:=Φ j.castSucc
  let d:=Scales.d q L j
  let τ:=tau q L j
  let ρ:=tau q L n/τ
  let Z:=fun mode=>reference h mode t
  let F:=coupledRhs q L t j n N Ω μ φ
  let path:=fun mode z=>actualParameters q L (μ mode) j (φ mode) (time te (tau q L n) z)
  have hn:=(hc.resolve_left (by decide)).1.le
  have hjN:=j.isLt.le.trans hn
  have hEnd:=hT.2.trans hg.2.2.choose_spec.2.1.1.2
  have htH:t∈Icc (0:ℝ) H:=⟨ht.1.le,ht.2.le.trans hT.2⟩
  have one (mode:Fin 2):=on_unit h h3 mode
  have disk (mode:Fin 2) (k:ℕ) (i:Fin 4):=disk_properties h mode k i
  have hRows:=(BootstrapNativeParameterJets.on_chart hg hl.1 hl.2 hu hδ hT hc hΦ).1
  have hParam (mode:Fin 2):=(hRows j.castSucc t (Ioo_subset_Icc_self ht) mode).2
  have hcarrier (mode:Fin 2) (k:ℕ) (hk:k≤N) (i:Fin 4):=BootstrapChartMaterial.macro_carrier hg mode htH hk i
  have hsmall:eta q L j<1/256:=(hη.2 j).2.1
  have hgeo:=coarse_geometry_at h3 hl.1 hC.1 hC.2.1.le (by simpa only [mul_one] using hm) hEnd hκ
    (by norm_num:(1/256:ℝ)<1/128) (fun _=>hn) j hsmall (fun mode=>(one mode).1) μ (initial h)
    (fun mode k _ i=>((one mode).2.2 k i).1) (fun mode k _ i=>(disk mode k i).1 1)
    (fun mode k _ i=>(disk mode k i).1 ⊤) (fun mode k _ i=>Eventually.of_forall (disk mode k i).2.1)
    (fun mode k _ i=>(disk mode k i).2.2.1) (G j) (hG.1.1.1 j) ht hclock φ Z hcarrier hParam
  have hmargin:4*(d*(2*eta q L j))<C.δloc*R L j:=
    (by dsimp only [d,Scales.a];ring:4*(d*(2*eta q L j))=8*a q L j).trans_lt hgeo.2.2.2.2
  have hShape (mode:Fin 2):=observed_shape_at zero_lt_one h3 hl.1 hl.2 hC.1 hC.2.1.le j.isLt.le hn
    (one mode).1 (one mode).2.1 (OriginalFiniteDiskNorms.mem_finite _ _ _ (h.initialCenters mode) 1)
    (OriginalFiniteDiskNorms.mem_finite _ _ _ (h.initialCenters mode) ⊤) (μ mode) (initial h mode)
    (fun k _ i=>((one mode).2.2 k i).1) (Eventually.of_forall (congrFun (initial_partition h mode)))
    (fun k _ i=>(disk mode k i).1 1) (fun k _ i=>(disk mode k i).1 ⊤)
    (fun k _ i=>Eventually.of_forall (disk mode k i).2.1) (fun k _ i=>(disk mode k i).2.2.1)
    (fun k _ i=>(disk mode k i).2.2.2) (fun k _ i=>((one mode).2.2 k i).2.1)
    ⟨ht.1,ht.2.trans_le hEnd⟩ hObs (φ mode) (Z mode) (hcarrier mode) (hgeo.2.1 mode)
    (2*eta q L j) (1/2) (mul_pos (by norm_num) (eta_pos q L j)) (by norm_num) (by linarith only [hsmall])
    hmargin (hgeo.2.2.1 mode) (hgeo.2.2.2.1 mode) (hParam mode).1 (hParam mode).2.1 (hParam mode).2.2
  have hOff (mode:Fin 2):=observed_offset_at zero_lt_one j.isLt.le hn (one mode).1 (one mode).2.1
    (OriginalFiniteDiskNorms.mem_finite _ _ _ (h.initialCenters mode) 1)
    (OriginalFiniteDiskNorms.mem_finite _ _ _ (h.initialCenters mode) ⊤) (μ mode) (initial h mode)
    (fun k _ i=>((one mode).2.2 k i).1) (Eventually.of_forall (congrFun (initial_partition h mode)))
    (fun k _ i=>(disk mode k i).1 1) (fun k _ i=>(disk mode k i).1 ⊤) (fun i=>(disk mode j i).2.2.2)
    (fun i=>((one mode).2.2 j i).2.1) ⟨ht.1,ht.2.trans_le hEnd⟩ hObs (φ mode)
  have htime:time 0 τ (t/τ)=t:=by rw [time,zero_add,mul_div_cancel₀ _ (tau_pos q L j).ne']
  let u:=t/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h j)
  let un:=fun h=>velocity 0 τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h s i=>ClusterCorrectedTransport.centers (ν h) i s
  let γ:=fun h s=>CenteredChart.axesCLM (y h s)
  let Θ:=fun h s=>φ h (time 0 τ s)
  let p:Fin 2→FullChartSmooth.Parameters:=fun h=>
    ((Intrinsic.A (γ h u).1.1 (γ h u).1.2,ActualSaddle.U (γ h u).1.1 (γ h u).1.2,
      ActualSaddle.V (γ h u).1.1 (γ h u).1.2),(Θ h u,(γ h u).2))
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let yc:=fun h i=>y h u i-m h
  let Hc:=fun h=>HierarchyNormalizedRemoteSplit.centered 0 τ d (commonLower q L n j strength (μ h)) u (m h)
  let Hn:=fun h=>if j<n then HierarchyNormalizedRemoteSplit.centered 0 τ d
    (fun t x=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ h k i t) n x) u (m h) else 0
  let Hu:=fun h=>HierarchyNormalizedRemoteSplit.centered 0 τ d (upper q L N n strength (μ h)) u (m h)
  let e:=fun h i=>deriv (TransportMoment.centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (ClusterCorrectedTransport.centers (ν h)) (Vn h) u i
  let Q:Fin 2→SourceShapeProjection.Shape:=fun h=>
    (0,coordinateRate (p h).1*(p h).1.2.1,-coordinateRate (p h).1*(p h).1.2.2)+
      SourceQuadraticShapeDifference.coordinateError (p h)+
      SourceShapeProjection.projected (p h) (Hc h)+SourceShapeProjection.projected (p h) (Hn h)+
      SourceShapeProjection.projected (p h) (Hu h)+HierarchySourceShapeResidualC1.patch (p h) (e h)
  let Xr:=fun h=>SourceOffsetProjection.projected (yc h) (Hc h)+
    SourceOffsetProjection.projected (yc h) (Hn h)+SourceOffsetProjection.projected (yc h) (Hu h)+
    SourceOffsetProjection.Loff (e h)
  have hP (mode:Fin 2):p mode=actualParameters q L (μ mode) j (φ mode) t:=by
    dsimp only [p,γ,y,ν,Θ,u,ClusterCorrectedTransport.centers,SourceNormalizationExteriorC1.components,actualParameters]
    rw [htime]
  have hsJet (mode:Fin 2):HasDerivAt (fun z=>(path mode z).1) (ρ • Q mode) s:=by
    simpa only [←hP mode] using (hShape mode).2.2.2.2.1
  have hoJet (mode:Fin 2):HasDerivAt (fun z=>(path mode z).2.2) (ρ • Xr mode) s:=(hOff mode).2.2.2.1
  have hsD:=((hsJet 1).sub (hsJet 0)).congr_deriv (smul_sub ρ _ _).symm
  have hoD:=((hoJet 1).sub (hoJet 0)).congr_deriv (smul_sub ρ _ _).symm
  have hpD:=BootstrapCoarserPhaseRate.on_chart hg hl.1 hl.2 hu hδ hT hc hΦ j ht hObs
  have full:HasDerivAt (fun z=>path 1 z-path 0 z) (ρ • F) s:=hsD.prodMk (hpD.prodMk hoD)
  exact ⟨fun mode=>(hShape mode).1,fun mode=>(hShape mode).2.1,
    fun mode=>⟨hsJet mode,(hsJet mode).deriv⟩,fun mode=>⟨hoJet mode,(hoJet mode).deriv⟩,full,full.deriv⟩

end EulerLean.Patch.BootstrapCoarserVectorJet
