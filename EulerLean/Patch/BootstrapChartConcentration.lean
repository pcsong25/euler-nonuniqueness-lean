import EulerLean.Patch.BootstrapChartMaterial
import EulerLean.Patch.BootstrapChartGap
import EulerLean.Patch.BootstrapChartClock
import EulerLean.Patch.OriginalShortClockGeometry
import EulerLean.Patch.BootstrapInitialPatches
import EulerLean.Patch.BootstrapInitialChart

/-! The same technical witness is applied to the actual native tagged
histories. All ages below start at physical zero. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapChartConcentration
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic ClusterCorrectedTransport
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41
open BootstrapSectionTimes
open HierarchySourceCurrentWeightedDefectC1 SourceNormalizationJetsC1
open scoped ENNReal Topology
variable {q L H : ℝ} {N : ℕ} {hq : 1<q}

/-- The same compact source budget controls the literal defect integral.
This is the existing SourceChartBootstrap calculation, with no new field
or norm substituted for the actual defect. -/
private theorem defect_integral_lt {S r C : ℝ} (μ : Fin 4 → ℝ → Plane → ℝ)
    (V : ℝ → Plane → Plane) (O : ℝ → ℝ)
    (hWI : Integrable (fun v => (PrescribedExteriorTransport.sourceDefect strength μ V
      (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) O v : ℝ))
        ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hBI : Integrable (LiteralNormSourceSupport.budget r strength μ V O)
      ((volume : Measure ℝ).restrict (Icc 0 S)))
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) S)
    (hb : BddAbove (SourceRotationBudget.instantaneous r μ V O '' Icc (0 : ℝ) z))
    (hcap : SourceRotationBudget.total z r strength μ V O < C) :
    (∫ v in 0..z, (PrescribedExteriorTransport.sourceDefect strength μ V
      (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) O v : ℝ)) < C := by
  have hSub : Icc (0 : ℝ) z ⊆ Icc (0 : ℝ) S := Icc_subset_Icc le_rfl hz.2
  have hWI' := (intervalIntegrable_iff_integrableOn_Icc_of_le hz.1).mpr
    ((show IntegrableOn _ (Icc 0 S) (volume:Measure ℝ) from hWI).mono_set hSub)
  have hBI' := (intervalIntegrable_iff_integrableOn_Icc_of_le hz.1).mpr
    ((show IntegrableOn _ (Icc 0 S) (volume:Measure ℝ) from hBI).mono_set hSub)
  have hDom (v : ℝ) : (PrescribedExteriorTransport.sourceDefect strength μ V
      (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) O v : ℝ) ≤
        LiteralNormSourceSupport.budget r strength μ V O v := by
    obtain ⟨hA,hB,hH⟩ := SourceExteriorNormIdentification.norms_nonneg (2*r) strength (centers μ) V v
    change _ ≤ _+_+_+_+_+_
    linarith only [hA,hB,hH,sq_nonneg (SourceExteriorNormIdentification.hessianNorm (2*r) (centers μ) V v),abs_nonneg (deriv O v)]
  have hLe := intervalIntegral.integral_mono_ae_restrict hz.1 hWI' hBI' (Eventually.of_forall hDom)
  have hSup0 : 0 ≤ sSup (SourceRotationBudget.instantaneous r μ V O '' Icc (0 : ℝ) z) :=
    (add_nonneg (abs_nonneg (O 0)) ENNReal.toReal_nonneg).trans
      (le_csSup hb (mem_image_of_mem _ ⟨le_rfl,hz.1⟩))
  have hTotal : (∫ v in 0..z, LiteralNormSourceSupport.budget r strength μ V O v) ≤
      SourceRotationBudget.total z r strength μ V O := by
    change _ ≤ sSup (SourceRotationBudget.instantaneous r μ V O '' Icc (0 : ℝ) z) + _
    linarith only [hSup0]
  exact (hLe.trans hTotal).trans_lt hcap

private theorem quantity_at {T d η τ C r : ℝ} (hd : 0<d) (hη : 0<η) (hτ : 0<τ)
    (μ : Fin 4→ℝ→Plane→ℝ) (un : ℝ→Plane→Plane)
    (hConc : HierarchySourceConcentrationC1.Concentration η r C (T/τ)
      (SourceNormalizationExteriorC1.components 0 τ d μ) un)
    {t : ℝ} (ht : t∈Icc (0:ℝ) T) (i : Fin 4)
    (h1 : MemLp (μ i t) 1 volume) (hTop : MemLp (μ i t) ⊤ volume)
    (hpos : ∀ᵐx∂(volume:Measure Plane),0≤μ i t x) (hmass : (∫x,μ i t x)=1)
    {b : Plane} {R : ℝ} (hcar : ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall b R→μ i t x=0) :
    BootstrapPatchQuantity.quantity d η (t/τ) (μ i t)≤C := by
  have hs:t/τ∈Icc (0:ℝ) (T/τ):=⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
  have he:time 0 τ (t/τ)=t:=by dsimp only [time];field_simp;ring
  obtain ⟨hv,hD,hSum,_,_,hm,hCar,_,_⟩:=hConc.1 (t/τ) hs i
  change 0≤variance (CanonicalSpatialRescaling.density d 1 (μ i (time 0 τ (t/τ)))) at hv
  change 0≤deficit η (CanonicalSpatialRescaling.density d 1 (μ i (time 0 τ (t/τ)))) at hD
  change variance (CanonicalSpatialRescaling.density d 1 (μ i (time 0 τ (t/τ))))+
    deficit η (CanonicalSpatialRescaling.density d 1 (μ i (time 0 τ (t/τ))))≤C*η^2 at hSum
  simp only [he] at hv hD hSum
  simp only [ClusterCorrectedTransport.centers,SourceNormalizationExteriorC1.components,he] at hm hCar
  exact (BootstrapPatchQuantity.of_normalized hd hη hs.1 h1 hTop hpos hmass hcar
    (by linarith only [hD,hSum]) (by linarith only [hv,hSum]) hm hCar).2

/-- No quiet unstable cap is required here. The selected technical
certificate is applied to the same actual disks and full-age budget. -/
theorem on_chart {C : Constants} {B : BootstrapRegimeComparison.Constants}
    {ref : Reference} {h : Pair q L N hq} (hb : Regime C B ref h H)
    {B0 ψ : ℝ} {v : VortexState} (hp : Prepared h B0 v ψ)
    {Cfr Ccap η0 : ℝ}
    (hfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hCap : HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 lambda≤Ccap)
    (hCrot : 1≤C.Crot)
    (hTechnical : HierarchyQuietConcentrationC1.TechnicalData (C.cstar/32) Ccap η0 C.Crot)
    (hL : Real.log 8≤L) (hScale : Real.log 2≤3*alpha q*L)
    (hMargins : ScaleMarginsAt q L)
    (hEta : ∀ j:ℕ,0<eta q L j ∧ eta q L j<η0 ∧ eta q L j<1)
    (hU : 2*C.hStar≤1/16) (hδstar : C.δstar≤1/16) (hcstar : C.cstar≤1)
    (hArc : C.δarc≤1/128) (hCone : 4≤C.c₀*C.Kout)
    (hSmall : ∀ j:ℕ,B0*ReferenceBox.width q L j≤1/16)
    (hMargin : ∀ j:ℕ,4*(d q L j*(C.cstar/32))<C.δloc*R L j)
    (hRem : ∀ j:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient (2*C.Crot) (C.cstar/2)*
      SourceErrorSmall.cost q L j<1)
    {T : ℝ} (hT : 0<T) (hTH : T≤H) {n : ℕ} (hn : n≤N) (mode : Fin 2)
    (hMode : mode=0 ∨ n<N)
    (hChart : ∀ t∈Icc (0:ℝ) T,inStage q L N n H C.hStar C.Rout (tags h) mode .chart t) :
    let μ:=canonicalTags h mode
    let Ω:=(h.evolution mode).vorticity
    SourceChartBootstrap.QuietBounds q L (C.cstar/32) C.Crot (2*C.Crot) Ccap T n μ Ω := by
  have h3:=hb.1
  have hg:=hb.2.2.choose_spec.2.1
  have hH:=hg.1
  have hPos:=hb.2.1.1
  have hδ:=hPos.1
  have hδmax:=hPos.2.1.le
  have hcs:=hPos.2.2.2.2.1
  have ht1 (t:ℝ) (ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans (hTH.trans hH.2)⟩
  let μ:=canonicalTags h mode
  let Ω:=(h.evolution mode).vorticity
  let Ω0:=SignedHierarchyData.finiteDatum q L (N+1) (h.initialCenters mode)
  let F:=CanonicalRegularFlow.forward Ω
  let Y:=CanonicalRegularFlow.inverse Ω
  have hAll:=on_unit h h3 mode
  have hf:=hAll.1.restrict hT.le (hTH.trans hH.2)
  have htr (k:ℕ) (_hk:k≤N) (i:Fin 4):=(hAll.2.2 k i).1.restrict (hTH.trans hH.2)
  have hμ (k:ℕ) (_hk:k≤N) (i:Fin 4):=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hAll.2.2 k i).2.1 (hTH.trans hH.2)
  have hZ:= (TransportedCanonicalReference.bounds
    (M:=(eLpNorm Ω0 1 volume).toReal+(eLpNorm Ω0 (ENNReal.ofReal q) volume).toReal)
    zero_lt_one (by linarith only [h3]) hAll.1 hAll.2.1
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ 1)
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ ⊤) le_rfl).1
  have hCarrier (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (i:Fin 4):=
    BootstrapChartMaterial.macro_carrier hb mode ⟨ht.1,ht.2.trans hTH⟩ hk i
  have hBox (t:ℝ) (ht:t∈Icc (0:ℝ) T):axes q L n μ t∈SourceQuietChartClosure.sourceBox:=by
    rw [BootstrapChartMaterial.canonical_axes h h3 mode n (ht1 t ht)]
    exact BootstrapChartMaterial.source_box_of_chart hU hδstar
      ((hg.2.2 mode n hn t ⟨ht.1,ht.2.trans hTH⟩).2.2.2.2.1 (hChart t ht)).1
  have hTopNow (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):MemLp (μ n i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hf (htr n hn i)
      ((disk_properties h mode n i).1 ⊤) t ht).1
  have hCenters (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):
      centers (μ n) i t∈Metric.closedBall (reference h mode t+(R L n:Plane)) (C.δloc*R L n):=by
    have hprop:=ActiveTransportTransfer.properties_of_original_transport (hf.inverse_at t ht)
      (htr n hn i t ht) (memLp_one_iff_integrable.mp ((disk_properties h mode n i).1 1))
      (Eventually.of_forall (disk_properties h mode n i).2.1)
    exact (SourceProbabilityCentroidBall.centroid_mem_closedBall
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hf (htr n hn i)
        ((disk_properties h mode n i).1 1) t ht).1 (hTopNow t ht i) hprop.2.1
      (hprop.2.2.trans (disk_properties h mode n i).2.2.1)
      (mul_nonneg hδ.le (R_pos L n).le) (hCarrier t ht n hn i)).2.2
  obtain ⟨θ,hθ⟩:=SourceQuietChartPaths.exists_phase (axes q L n μ) (Icc (0:ℝ) T) hBox
  have hRadius (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):
      ‖centers (μ n) i t-Vortex.centroid (centers (μ n) 0 t) (centers (μ n) 1 t)
        (centers (μ n) 2 t) (centers (μ n) 3 t)‖≤2*d q L n:=by
    obtain ⟨hA,hUt,hV,hX,hchart⟩:=hθ t ht
    exact (SourceChartPhysicalRadiusC1.bound_at (d_pos q L n) (fun i=>μ n i t) (hTopNow t ht)
      (fun _=>reference h mode t+(R L n:Plane)) (fun _=>C.δloc*R L n)
      (hCarrier t ht n hn) hA hUt hV hX hchart).2 i
  obtain ⟨Uinit,hUinit,hDisk⟩:=BootstrapChartMaterial.prepared_chart_disks hp hn mode hMode hSmall
  let τ:=tau q L n
  have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) (T/τ)):time 0 τ s∈Icc (0:ℝ) T:=by
    simp only [time,zero_add]
    exact ⟨mul_nonneg (tau_pos q L n).le hs.1,
      by simpa only [mul_comm] using (le_div_iff₀ (tau_pos q L n)).mp hs.2⟩
  have hOld:=OriginalShortClockGeometry.concentration_at h3 hL hScale hfr hCap hCrot
    (div_pos hcs (by norm_num)) (by linarith only [hcstar]) hδ hδmax
    (div_pos hcs (by norm_num)) (by linarith only [hcstar]) hTechnical hMargins hEta hMargin hRem
    hT (hTH.trans hH.2) hn hf (hAll.2.1.restrict (hTH.trans hH.2))
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ 1) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ ⊤)
    μ (initial h mode) htr (Eventually.of_forall fun x=>congrFun (initial_partition h mode) x)
    (fun k _ i=>(disk_properties h mode k i).1 1) (fun k _ i=>(disk_properties h mode k i).1 ⊤)
    (fun k _ i=>Eventually.of_forall (disk_properties h mode k i).2.1)
    (fun k _ i=>(disk_properties h mode k i).2.2.1)
    (fun k _ i=>(disk_properties h mode k i).2.2.2) hμ
    (reference h mode) hZ.contDiffOn.absolutelyContinuousOnInterval hZ.contDiffOn
    hCarrier hCenters
    (fun t ht k hk l=>BootstrapChartGap.same_index_source_gap hb hArc hCone mode ⟨ht.1.le,ht.2.le.trans hTH⟩
      (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_of_mem_erase hk))) l)
    hRadius
    (fun t ht=>by simpa only [show 4*(2*C.Crot)=8*C.Crot by ring] using
      BootstrapChartMaterial.chart_variance hb mode hn ⟨ht.1,ht.2.trans hTH⟩ (hChart t ht))
    (R L n:Plane) Uinit 0 hUinit hDisk
    (fun s hs i=>BootstrapChartMaterial.normalized_chart_carrier hb mode hn
      ⟨(hTime s hs).1,(hTime s hs).2.trans hTH⟩ (hChart _ (hTime s hs)) i)
    (fun s=>action q L n μ (time 0 τ s)) (fun s=>unstable q L n μ (time 0 τ s))
    (fun s=>stable q L n μ (time 0 τ s)) (fun s=>θ (time 0 τ s)) (fun s=>offset q L n μ (time 0 τ s))
    (fun s hs=>(hθ _ (hTime s hs)).1) (fun s hs=>(hθ _ (hTime s hs)).2.1)
    (fun s hs=>(hθ _ (hTime s hs)).2.2.1) (fun s hs=>(hθ _ (hTime s hs)).2.2.2.1)
    (fun s hs=>(hθ _ (hTime s hs)).2.2.2.2)
  have hShape:=BootstrapChartMaterial.shape_on_chart hb hp hL hScale hU hδstar
    (hcstar.trans (by norm_num : (1:ℝ)≤2)) hSmall hT hTH hn mode hMode hChart (hMargin n)
  refine ⟨hOld.2.2.2,hShape.2,hShape.1,?_,hOld.1,hOld.2.1,hOld.2.2.1,?_⟩
  · intro t ht i
    have hprop:=ActiveTransportTransfer.properties_of_original_transport (hf.inverse_at t ht)
      (htr n hn i t ht) (memLp_one_iff_integrable.mp ((disk_properties h mode n i).1 1))
      (Eventually.of_forall (disk_properties h mode n i).2.1)
    exact quantity_at (d_pos q L n) (eta_pos q L n) (tau_pos q L n) (μ n) _ hOld.2.2.2 ht i
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hf (htr n hn i)
        ((disk_properties h mode n i).1 1) t ht).1 (hTopNow t ht i) hprop.2.1
      (hprop.2.2.trans (disk_properties h mode n i).2.2.1) (hCarrier t ht n hn i)
  · intro z hz
    exact defect_integral_lt _ _ _ hShape.2.1 hOld.2.1 hz (hOld.2.2.1 z hz).1 (hOld.2.2.1 z hz).2.1

/-- An AE change of density representatives preserves the actual source
defect at interior times, including its genuine mean-path derivative. -/
private theorem source_defect_congr {S s : ℝ} (hs:s∈Ioo (0:ℝ) S)
    (μ ν : Fin 4→ℝ→Plane→ℝ) (u : ℝ→Plane→Plane) (O P : ℝ→ℝ)
    (he : ∀t∈Icc (0:ℝ) S,∀i,μ i t=ᵐ[volume] ν i t) (hO:O s=P s) :
    (PrescribedExteriorTransport.sourceDefect strength μ
      (ClusterVarianceDynamics.exteriorField strength μ u) (SourceMeanCenter.center μ)
      (deriv (SourceMeanCenter.center μ)) O s:ℝ)=
    (PrescribedExteriorTransport.sourceDefect strength ν
      (ClusterVarianceDynamics.exteriorField strength ν u) (SourceMeanCenter.center ν)
      (deriv (SourceMeanCenter.center ν)) P s:ℝ) := by
  have hc (t:ℝ) (ht:t∈Icc (0:ℝ) S) (i:Fin 4):centers μ i t=centers ν i t:=
    integral_congr_ae ((he t ht i).mono fun x hx=>congrArg (fun a:ℝ=>a • x) hx)
  have hm (t:ℝ) (ht:t∈Icc (0:ℝ) S):SourceMeanCenter.center μ t=SourceMeanCenter.center ν t:=by
    simp only [SourceMeanCenter.center,SourceMeanCenter.mean,hc t ht]
  have hmNear:SourceMeanCenter.center μ=ᶠ[𝓝 s] SourceMeanCenter.center ν:=by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact hm t ⟨ht.1.le,ht.2.le⟩
  have hCluster:ClusterVarianceDynamics.clusterVorticity strength μ s=ᵐ[volume]
      ClusterVarianceDynamics.clusterVorticity strength ν s:=by
    filter_upwards [ae_all_iff.mpr (he s ⟨hs.1.le,hs.2.le⟩)] with x hx
    change (∑i:Fin 4,strength i*μ i s x)=∑i:Fin 4,strength i*ν i s x
    exact Finset.sum_congr rfl (fun i _=>congrArg (fun a:ℝ=>strength i*a) (hx i))
  have hField (x:Plane):ClusterVarianceDynamics.exteriorField strength μ u s x=
      ClusterVarianceDynamics.exteriorField strength ν u s x:=by
    unfold ClusterVarianceDynamics.exteriorField canonicalVelocity
    congr 1
    exact integral_congr_ae (hCluster.mono fun y hy=>congrArg (fun a:ℝ=>a • kernel (x-y)) hy)
  simp only [PrescribedExteriorTransport.sourceDefect,PrescribedExteriorTransport.sourceRelativeVelocity,
    PrescribedExteriorTransport.sourcePointVelocity,hc s ⟨hs.1.le,hs.2.le⟩,hField,
    hm s ⟨hs.1.le,hs.2.le⟩,hmNear.deriv_eq,hO]

private theorem normalized_ae (h : Pair q L N hq) (h3:3≤q) (mode:Fin 2) (n:ℕ)
    {s:ℝ} (hs:s∈Icc (0:ℝ) (1/tau q L n)) (i:Fin 4) :
    SourceNormalizationExteriorC1.components 0 (tau q L n) (d q L n) (canonicalTags h mode n) i s=ᵐ[volume]
      SourceNormalizationExteriorC1.components 0 (tau q L n) (d q L n) (tags h mode n) i s := by
  have ht:time 0 (tau q L n) s∈Icc (0:ℝ) 1:=by
    simp only [time,zero_add]
    exact ⟨mul_nonneg (tau_pos q L n).le hs.1,
      by simpa only [mul_comm] using (le_div_iff₀ (tau_pos q L n)).mp hs.2⟩
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume:Measure Plane) (d_pos q L n).ne').ae_eq
    (((on_unit h h3 mode).2.2 n i).2.2 _ ht)] with x hx
  exact congrArg (fun a:ℝ=>(d q L n)^2/1*a) hx

/-- The native frame uses the original inverse-map tags. The canonical
representative gives exactly the same defect at every genuine interior
physical time; no global coordinate extension is used. -/
theorem rotation_defect_eq (h : Pair q L N hq) (h3:3≤q) (mode:Fin 2) (n:ℕ)
    {s:ℝ} (hs:s∈Ioo (0:ℝ) (1/tau q L n)) :
    let τ:=tau q L n
    let dₙ:=d q L n
    let ν:=SourceNormalizationExteriorC1.components 0 τ dₙ (canonicalTags h mode n)
    let un:=velocity 0 τ dₙ (fun t=>canonicalVelocity ((h.evolution mode).vorticity t))
    let O:=fun v=>τ*SourceActionRotationC0.rotation τ dₙ (canonicalTags h mode n) (time 0 τ v)
    (PrescribedExteriorTransport.sourceDefect strength ν
      (ClusterVarianceDynamics.exteriorField strength ν un) (SourceMeanCenter.center ν)
      (deriv (SourceMeanCenter.center ν)) O s:ℝ)=rotationDefect h mode n s := by
  apply source_defect_congr hs _ _ _ _ _ (fun t ht=>normalized_ae h h3 mode n ht)
  have ht:time 0 (tau q L n) s∈Icc (0:ℝ) 1:=by
    simp only [time,zero_add]
    exact ⟨mul_nonneg (tau_pos q L n).le hs.1.le,
      by simpa only [mul_comm] using (le_div_iff₀ (tau_pos q L n)).mp hs.2.le⟩
  have hc (i:Fin 4):centers (canonicalTags h mode n) i (time 0 (tau q L n) s)=
      centers (tags h mode n) i (time 0 (tau q L n) s):=
    integral_congr_ae ((((on_unit h h3 mode).2.2 n i).2.2 _ ht).mono
      fun x hx=>congrArg (fun a:ℝ=>a • x) hx)
  simp only [SourceActionRotationC0.rotation,SourceActionRotationC0.action,hc]

/-- Transfer of the actual frame budget back to the stored original
inverse-map representatives. Only interior germs of the real mean paths
are compared; no endpoint derivative is assigned. -/
theorem original_defect_budget (h : Pair q L N hq) (h3:3≤q) (mode:Fin 2) (n:ℕ)
    {T r Crot Cvar Ccap:ℝ} (hT:0≤T) (hT1:T≤1)
    (hBounds:SourceChartBootstrap.QuietBounds q L r Crot Cvar Ccap T n
      (canonicalTags h mode) (h.evolution mode).vorticity) :
    IntervalIntegrable (rotationDefect h mode n) volume 0 (T/tau q L n) ∧
      ∀z∈Icc (0:ℝ) (T/tau q L n), (∫s in 0..z,rotationDefect h mode n s)<Ccap := by
  let τ:=tau q L n
  let dₙ:=d q L n
  let ν:=SourceNormalizationExteriorC1.components 0 τ dₙ (canonicalTags h mode n)
  let un:=velocity 0 τ dₙ (fun t=>canonicalVelocity ((h.evolution mode).vorticity t))
  let O:=fun v=>τ*SourceActionRotationC0.rotation τ dₙ (canonicalTags h mode n) (time 0 τ v)
  let W:=fun s=>(PrescribedExteriorTransport.sourceDefect strength ν
    (ClusterVarianceDynamics.exteriorField strength ν un) (SourceMeanCenter.center ν)
    (deriv (SourceMeanCenter.center ν)) O s:ℝ)
  obtain ⟨hConc,hRaw,hShape,hQ,hO,hBI,hTotals,hDef⟩:=hBounds
  have hWI:Integrable W ((volume:Measure ℝ).restrict (Icc 0 (T/τ))):=hRaw.1
  have hEq {s:ℝ} (hs:s∈Ioo (0:ℝ) (T/τ)):W s=rotationDefect h mode n s:=
    rotation_defect_eq h h3 mode n ⟨hs.1,hs.2.trans_le ((div_le_div_iff_of_pos_right (tau_pos q L n)).mpr hT1)⟩
  have hS:0≤T/τ:=div_nonneg hT (tau_pos q L n).le
  refine ⟨((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hWI).congr_uIoo ?_,?_⟩
  · rw [uIoo_of_le hS]
    intro s hs
    exact hEq hs
  · intro z hz
    have he:(∫s in 0..z,W s)=(∫s in 0..z,rotationDefect h mode n s):=
      intervalIntegral.integral_congr_Ioo_of_le hz.1 (fun s hs=>hEq ⟨hs.1,hs.2.trans_le hz.2⟩)
    rw [←he]
    exact hDef z hz

/-- The literal physical action is the native chart action of these
same genuine current first moments. -/
theorem physical_action_eq (h : Pair q L N hq) (h3:3≤q) (mode:Fin 2) (n:ℕ)
    {t:ℝ} (ht:t∈Icc (0:ℝ) 1) :
    SourceActionRotationC0.action (d q L n) (tags h mode n) t=action q L n (tags h mode) t := by
  unfold action axes
  simp only [BootstrapFiniteSections.normalized_center h h3 mode n _ ht]
  change Intrinsic.A ((2*d q L n)⁻¹ • (center (tags h mode n 0 t)-center (tags h mode n 1 t)))
    ((2*d q L n)⁻¹ • (center (tags h mode n 2 t)-center (tags h mode n 3 t))) =
    Intrinsic.A (((d q L n)⁻¹ • center (tags h mode n 0 t)-(d q L n)⁻¹ • center (tags h mode n 1 t))/2)
      (((d q L n)⁻¹ • center (tags h mode n 2 t)-(d q L n)⁻¹ • center (tags h mode n 3 t))/2)
  congr 1 <;> simp only [mul_inv_rev,smul_sub,Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_ofNat,div_eq_mul_inv] <;> ring

private theorem canonical_physical_action (h : Pair q L N hq) (h3:3≤q) (mode:Fin 2) (n:ℕ)
    {t:ℝ} (ht:t∈Icc (0:ℝ) 1) :
    SourceActionRotationC0.action (d q L n) (canonicalTags h mode n) t=action q L n (tags h mode) t := by
  have hc (i:Fin 4):centers (canonicalTags h mode n) i t=centers (tags h mode n) i t:=
    integral_congr_ae ((((on_unit h h3 mode).2.2 n i).2.2 t ht).mono fun x hx=>congrArg (fun a:ℝ=>a • x) hx)
  rw [←physical_action_eq h h3 mode n ht]
  simp only [SourceActionRotationC0.action,hc]

/-- Original physical midpoint and native normalized offset agree at
every closed time of the genuine finite Euler history. -/
theorem offset_eq_midpoint (h : Pair q L N hq) (h3:3≤q) (mode:Fin 2) (n:ℕ)
    {t:ℝ} (ht:t∈Icc (0:ℝ) 1) :
    offset q L n (tags h mode) t=(d q L n)⁻¹ •
      HierarchySourceMidpointDynamicsC1.midpoint (tags h mode n) t := by
  unfold offset axes
  simp only [BootstrapFiniteSections.normalized_center h h3 mode n _ ht]
  change midpointOffset ((d q L n)⁻¹ • center (tags h mode n 0 t))
    ((d q L n)⁻¹ • center (tags h mode n 1 t))
    ((d q L n)⁻¹ • center (tags h mode n 2 t))
    ((d q L n)⁻¹ • center (tags h mode n 3 t)) = _
  rw [HierarchySourceMidpointDynamicsC1.midpoint_eq_offset]
  simp only [midpointOffset,Complex.real_smul,ClusterCorrectedTransport.centers]
  ring

/-- Printed Proposition4.3 at the original representatives and original
physical age, including every closed defect subprefix. -/
def Bounds (C:Constants) (h:Pair q L N hq) (T:ℝ) (n:ℕ) (mode:Fin 2) : Prop :=
  (∀t∈Icc (0:ℝ) T,
    (∀i:Fin 4,BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n)
      (tags h mode n i t)≤C.Crot) ∧
    |stable q L n (tags h mode) t|≤C.CV*(tau q L n*(Scales.h L)^beta q+(eta q L n)^2) ∧
    |action q L n (tags h mode) t-1|≤C.CA*((Scales.h L)^beta q+(eta q L n)^2/tau q L n)*t ∧
    ‖HierarchySourceMidpointDynamicsC1.midpoint (tags h mode n) t‖≤
      C.Cχ*(Scales.h L)^(beta q+2)*(R L n)^(1+7*alpha q) ∧
    ‖HierarchySourceMidpointDynamicsC1.midpoint (tags h mode n) t‖/d q L n≤
      C.Cχ*(Scales.h L)^(beta q+1)*(R L n)^(5*alpha q) ∧
    (‖HierarchySourceMidpointDynamicsC1.midpoint (tags h mode n) t‖/d q L n)^2/tau q L n≤
      C.Cχ*(Scales.h L)^(3*beta q)*(R L n)^(9*alpha q)) ∧
  IntervalIntegrable (rotationDefect h mode n) volume 0 (T/tau q L n) ∧
  ∀z∈Icc (0:ℝ) (T/tau q L n),(∫s in 0..z,rotationDefect h mode n s)≤C.CW

theorem physical_outputs (C:Constants) (h:Pair q L N hq) (h3:3≤q) (mode:Fin 2) (n:ℕ)
    {T Ccap:ℝ} (hT:0≤T) (hT1:T≤1)
    (hCV:HierarchySourceStableBoundC1.stableConstant (2*C.Crot)≤C.CV)
    (hCA:HierarchySourceActionIntegralC1.actionConstant (2*C.Crot)≤C.CA)
    (hChi:HierarchySourceMidpointScaleC1.offsetConstant (2*C.Crot)≤C.Cχ) (hCW:Ccap≤C.CW)
    (hBounds:SourceChartBootstrap.QuietBounds q L (C.cstar/32) C.Crot (2*C.Crot) Ccap T n
      (canonicalTags h mode) (h.evolution mode).vorticity) : Bounds C h T n mode := by
  obtain ⟨hI,hW⟩:=original_defect_budget h h3 mode n hT hT1 hBounds
  refine ⟨?_,hI,fun z hz=>(hW z hz).le.trans hCW⟩
  intro t ht
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hT1⟩
  have hc (i:Fin 4):centers (canonicalTags h mode n) i t=centers (tags h mode n) i t:=
    integral_congr_ae ((((on_unit h h3 mode).2.2 n i).2.2 t ht1).mono fun x hx=>congrArg (fun a:ℝ=>a • x) hx)
  have hMid:HierarchySourceMidpointDynamicsC1.midpoint (canonicalTags h mode n) t=
      HierarchySourceMidpointDynamicsC1.midpoint (tags h mode n) t:=by
    simp only [HierarchySourceMidpointDynamicsC1.midpoint,hc]
  obtain ⟨hV,hAI,hA,hM,hMd,hMsq⟩:=hBounds.2.2.1.2.2.2 t ht
  rw [canonical_physical_action h h3 mode n ht1] at hA
  change |stable q L n (canonicalTags h mode) t|≤_ at hV
  unfold stable at hV
  rw [BootstrapChartMaterial.canonical_axes h h3 mode n ht1] at hV
  rw [hMid] at hM hMd hMsq
  have hTau:=tau_pos q L n
  have hRad:=R_pos L n
  have hH:=Scales.h_pos L
  refine ⟨?_,hV.trans (mul_le_mul_of_nonneg_right hCV (by positivity)),
    hA.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA (by positivity)) ht.1),
    hM.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hChi (by positivity)) (by positivity)),
    hMd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hChi (by positivity)) (by positivity)),
    hMsq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hChi (by positivity)) (by positivity))⟩
  intro i
  rw [←quantity_congr (((on_unit h h3 mode).2.2 n i).2.2 t ht1) (d_pos q L n)]
  exact hBounds.2.2.2.1 t ht i

/-- Analytic allowances are fixed after the technical concentration
witness and before any scale or finite cutoff. Geometric radii are not
changed by this choice. -/
def analyticConstants (base : Constants) (Ctech Ccap : ℝ) : Constants :=
  { base with
    Crot:=Ctech
    BRef:=HierarchyQuietUnstableFacesC1.referenceConstant (2*Ctech)
    CV:=1+|HierarchySourceStableBoundC1.stableConstant (2*Ctech)|
    CA:=1+|HierarchySourceActionIntegralC1.actionConstant (2*Ctech)|
    Cχ:=1+|HierarchySourceMidpointScaleC1.offsetConstant (2*Ctech)|
    CW:=1+|Ccap| }

theorem analyticConstants_positive (base:Constants) (hBase:base.positive)
    {Ctech Ccap:ℝ} (hK:1≤Ctech) : (analyticConstants base Ctech Ccap).positive := by
  obtain ⟨hd,hdmax,hh,hds,hcs,harc,hout,htp,_,hcarc,hpair,_,_,_,_,_,hc0,hC0,heps⟩:=hBase
  have hKpos:0<Ctech:=zero_lt_one.trans_le hK
  have hOff:0≤HierarchySourceMidpointScaleC1.offsetConstant (2*Ctech):=(sq_nonneg _).trans (le_max_right _ _)
  have hShape:0<HierarchySourceStableBoundC1.shapeConstant:=
    (Classical.choose_spec HierarchySourceShapeDynamicsC1.exists_bound).1
  refine ⟨hd,hdmax,hh,hds,hcs,harc,hout,htp,hKpos,hcarc,hpair,?_,?_,?_,?_,?_,hc0,hC0,heps⟩
  · dsimp only [analyticConstants];positivity
  · dsimp only [analyticConstants];positivity
  · dsimp only [analyticConstants];positivity
  · dsimp only [analyticConstants];positivity
  · dsimp only [analyticConstants,HierarchyQuietUnstableFacesC1.referenceConstant,
      HierarchySourceStableBoundC1.stableConstant]
    positivity

/-- Selecting the analytic allowances changes none of the already fixed
isolated-orbit or geometric reference margins. -/
theorem reference_valid {base:Constants} {ref:Reference} (hr:ref.valid base)
    {Ctech Ccap:ℝ} (hK:1≤Ctech) : ref.valid (analyticConstants base Ctech Ccap) :=
  ⟨analyticConstants_positive base hr.1 hK,hr.2⟩

/-- One selected technical witness and one cofinal scale work for every
native prepared history, every chart index and every positive prefix.
The full-age concentration and literal budget are consequences, not
fields requested from the regime. -/
theorem exists_native_constants {q Cfr : ℝ} (h3:3≤q)
    (base : Constants) (B : BootstrapRegimeComparison.Constants)
    (hBase:base.positive) (hB:B.admissible)
    (hfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hU:2*base.hStar≤1/16) (hδstar:base.δstar≤1/16) (hcstar:base.cstar≤1)
    (hArc:base.δarc≤1/128) (hCone:4≤base.c₀*base.Kout) (degrees:Finset ℕ) :
    let Ccap:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr base.hStar B.sEnt B.Cw B.cw lambda
    ∃ Ctech≥1,
      let C:=analyticConstants base Ctech Ccap
      ∀ Lbase:ℝ,∃L:ℝ,Lbase≤L ∧ Real.log 8≤L ∧
        Real.log 2≤3*alpha q*L ∧
        (∀{N:ℕ}{hq₀:1<q}{h:Pair q L N hq₀}{H:ℝ}{ref:Reference},
          Regime C B ref h H→
          ∀{ψ:ℝ}{v:VortexState},Prepared h C.BRef v ψ→
          ∀{T:ℝ},0<T→T≤H→∀{n:ℕ},n≤N→∀mode:Fin 2,
          (mode=0 ∨ n<N)→
          (∀t∈Icc (0:ℝ) T,inStage q L N n H C.hStar C.Rout (tags h) mode .chart t)→
          SourceChartBootstrap.QuietBounds q L (C.cstar/32) C.Crot (2*C.Crot) Ccap T n
            (canonicalTags h mode) (h.evolution mode).vorticity) ∧
        (∀{N:ℕ}{hq₀:1<q}{h:Pair q L N hq₀}{H:ℝ}{ref:Reference},
          Regime C B ref h H→∀{n:ℕ},n<N→∀t∈Icc (0:ℝ) H,
          (∀te,outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te→t≤te)→
          t/tau q L n<min 1 B.sEnt) := by
  dsimp only
  have hδ:=hBase.1
  have hδmax:=hBase.2.1.le
  have hh:=hBase.2.2.1
  have hcs:=hBase.2.2.2.2.1
  obtain ⟨hcw,hcwC,_,_,_,_,_,_,hEnt,hCs,_⟩:=hB
  have hCW:0<B.Cw:=hcw.trans hcwC
  obtain ⟨η0,hη0,hη01,Ctech,hK,hTechnical,Cr,hCr,Ccoef,hCoef,hAll⟩:=
    HierarchySourceCurrentWeightedConcentrationC1.exists_constants h3 hfr hh.le hEnt.le hCW hcw
      (base.cstar/2) 1 base.δloc (base.cstar/32)
      (div_pos hcs (by norm_num)) (by linarith only [hcstar]) zero_lt_one hδ hδmax
      (div_pos hcs (by norm_num)) (by linarith only [hcstar]) degrees
  let Ccap:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr base.hStar B.sEnt B.Cw B.cw lambda
  let C:=analyticConstants base Ctech Ccap
  have hfr0:0≤Cfr:=(zero_le_one.trans (le_max_left _ _)).trans hfr
  have hLambda:=lambda_pos
  have hPhase:0≤2*base.hStar*B.sEnt+4*B.Cw*base.hStar/(B.cw*(lambda/2)):=by positivity
  have hCap:HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 lambda≤Ccap:=by
    have he:=mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hPhase : (2:ℝ)≤
      2+(2*base.hStar*B.sEnt+4*B.Cw*base.hStar/(B.cw*(lambda/2)))) hfr0
    simpa only [Ccap,HierarchySourceBudgetSmallC1.sourceAllowance,mul_zero,zero_mul,zero_div,
      add_zero,add_assoc] using add_le_add (le_refl (10:ℝ)) he
  have hCp:0<base.Tplus:=hBase.2.2.2.2.2.2.2.1
  obtain ⟨A,hClock⟩:=eventually_atTop.mp (BootstrapChartClock.eventually_preentry_clock h3 C B
    (add_nonneg hCs.le hCp.le) (lt_min zero_lt_one hEnt))
  refine ⟨Ctech,hK,?_⟩
  intro Lbase
  obtain ⟨L,hLower,hL,hScale,hEta,hMargin,hMargins,hVarianceMargin,hDistance,hSchedule,
    hRefBox,hStatic,hMacro,hQuiet,hErr,hRem,hRefSmall,hCurrent⟩:=hAll (max Lbase A)
  refine ⟨L,(le_max_left _ _).trans hLower,hL,hScale,?_,?_⟩
  · intro N hq₀ h H ref hb ψ v hp T hT hTH n hn mode hMode hChart
    exact on_chart hb hp hfr hCap hK hTechnical hL hScale hMargins hEta hU hδstar hcstar
      hArc hCone (fun j=>(hRefBox j).le) hMargin hRem hT hTH hn mode hMode hChart
  · exact hClock L ((le_max_right _ _).trans hLower)

theorem at_zero {C:Constants} {h:Pair q L N hq} (h3:3≤q)
    (hPos:C.positive) (hRot:1≤C.Crot) {B0 ψ:ℝ}{v:VortexState}
    (hp:Prepared h B0 v ψ) (hSmall:∀j:ℕ,B0*ReferenceBox.width q L j≤1/16)
    (hEta:∀j:ℕ,eta q L j≤1) {n:ℕ} (hn:n≤N) (mode:Fin 2) (hMode:mode=0 ∨ n<N) :
    Bounds C h 0 n mode := by
  obtain ⟨u,hu,hAxes⟩:=BootstrapInitialChart.prepared_axes hp h3 mode hn hMode
  obtain ⟨hdom,hU,hV,hPars,hAnchor⟩:=BootstrapInitialChart.coordinates (hu.trans (hSmall n)) hAxes
  have hA:=congrArg (fun p:FullChartSmooth.Parameters=>p.1.1) hPars
  have hVp:=congrArg (fun p:FullChartSmooth.Parameters=>p.1.2.2) hPars
  have hX:=congrArg (fun p:FullChartSmooth.Parameters=>p.2.2) hPars
  change action q L n (tags h mode) 0=1 at hA
  change offset q L n (tags h mode) 0=0 at hX
  have hV0:stable q L n (tags h mode) 0=0:=hV.trans hVp
  have hM0:HierarchySourceMidpointDynamicsC1.midpoint (tags h mode n) 0=0:=by
    have he:(d q L n)⁻¹ • HierarchySourceMidpointDynamicsC1.midpoint (tags h mode n) 0=0:=by
      rw [←offset_eq_midpoint h h3 mode n (by simp),hX]
    exact (smul_eq_zero.mp he).resolve_left (inv_ne_zero (d_pos q L n).ne')
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hCV,hCA,hChi,hCW,_,_,_,_⟩:=hPos
  have hTau:=tau_pos q L n
  have hRad:=R_pos L n
  have hH:=Scales.h_pos L
  refine ⟨?_,by simp,?_⟩
  · intro t ht
    have ht0:t=0:=le_antisymm ht.2 ht.1
    subst t
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i
      simpa only [zero_div] using (BootstrapInitialPatches.quantity h mode n i (hEta n)).trans hRot
    · rw [hV0,abs_zero]
      positivity
    · simp [hA]
    · rw [hM0,norm_zero]
      positivity
    · rw [hM0,norm_zero,zero_div]
      positivity
    · rw [hM0,norm_zero,zero_div,zero_pow (by decide : (2:ℕ)≠0),zero_div]
      positivity
  · intro z hz
    have hz0:z=0:=le_antisymm (by simpa only [zero_div] using hz.2) hz.1
    subst z
    simpa using hCW.le

/-- Full native Proposition4.3 on every closed small-chart prefix of the
same original prepared finite pair. The technical constant is chosen
before the native allowances and one cofinal L precedes every cutoff.
Inactive original clocks, including absent donor sections, are retained. -/
theorem exists_improvements {q Cfr:ℝ} (h3:3≤q)
    (base:Constants) (B:BootstrapRegimeComparison.Constants)
    (hBase:base.positive) (hB:B.admissible)
    (hfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hU:2*base.hStar≤1/16) (hδstar:base.δstar≤1/16) (hcstar:base.cstar≤1)
    (hArc:base.δarc≤1/128) (hCone:4≤base.c₀*base.Kout) (degrees:Finset ℕ) :
    let Ccap:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr base.hStar B.sEnt B.Cw B.cw lambda
    ∃Ctech≥1,
      let C:=analyticConstants base Ctech Ccap
      ∀Lbase:ℝ,∃L:ℝ,Lbase≤L ∧ Real.log 8≤L ∧
        (∀{N:ℕ}{hq₀:1<q}{h:Pair q L N hq₀}{H:ℝ}{ref:Reference},
          Regime C B ref h H→∀{ψ:ℝ}{v:VortexState},Prepared h C.BRef v ψ→
          ∀{T:ℝ},T∈Icc (0:ℝ) H→∀{n:ℕ},n≤N→∀mode:Fin 2,
          inStage q L N n H C.hStar C.Rout (tags h) mode .chart T→Bounds C h T n mode) ∧
        (∀{N:ℕ}{hq₀:1<q}{h:Pair q L N hq₀}{H:ℝ}{ref:Reference},
          Regime C B ref h H→∀{n:ℕ},n<N→∀t∈Icc (0:ℝ) H,
          (∀te,outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te→t≤te)→
          t/tau q L n<min 1 B.sEnt) := by
  dsimp only
  obtain ⟨Ctech,hK,hAll⟩:=exists_native_constants h3 base B hBase hB hfr hU hδstar hcstar hArc hCone degrees
  let Ccap:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr base.hStar B.sEnt B.Cw B.cw lambda
  let C:=analyticConstants base Ctech Ccap
  have hOffset:0≤HierarchySourceMidpointScaleC1.offsetConstant (2*Ctech):=(sq_nonneg _).trans (le_max_right _ _)
  have hShape:0<HierarchySourceStableBoundC1.shapeConstant:=
    (Classical.choose_spec HierarchySourceShapeDynamicsC1.exists_bound).1
  have hRef:0≤C.BRef:=by
    dsimp only [C,analyticConstants,HierarchyQuietUnstableFacesC1.referenceConstant,
      HierarchySourceStableBoundC1.stableConstant]
    positivity
  obtain ⟨A,hSmallAll⟩:=eventually_atTop.mp (ReferenceBox.eventually_all_small h3 hRef
    (by norm_num : (0:ℝ)<1/16))
  refine ⟨Ctech,hK,?_⟩
  intro Lbase
  obtain ⟨L,hLower,hL,hScale,hCharts,hClock⟩:=hAll (max Lbase A)
  have hSmall:=fun j=>(hSmallAll L ((le_max_right _ _).trans hLower)).2 j
  have hL0:0≤L:=(Real.log_nonneg (by norm_num : (1:ℝ)≤8)).trans hL
  have hEta (j:ℕ):eta q L j≤1:=(SourceEtaSmall.eta_le_etaStar h3 hL0 j).trans (etaStar_le_one h3 hL0)
  refine ⟨L,(le_max_left _ _).trans hLower,hL,?_,hClock⟩
  intro N hq₀ h H ref hb ψ v hp T hTH n hn mode hChart
  have hMode:mode=0 ∨ n<N:=hChart.imp_right And.left
  by_cases hT:0<T
  · have hPast:∀t∈Icc (0:ℝ) T,inStage q L N n H C.hStar C.Rout (tags h) mode .chart t:=by
      intro t ht
      rcases hChart with hQ|⟨hn',hPos⟩
      · exact Or.inl hQ
      · exact Or.inr ⟨hn',fun ts hts=>ht.2.trans (hPos ts hts)⟩
    have hBounds:=hCharts hb hp hT hTH.2 hn mode hMode hPast
    apply physical_outputs C h h3 mode n hTH.1 (hTH.2.trans hb.2.2.choose_spec.2.1.1.2)
      (Ccap:=Ccap) ?_ ?_ ?_ ?_ hBounds
    all_goals exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  · have hT0:T=0:=le_antisymm (le_of_not_gt hT) hTH.1
    subst T
    exact at_zero h3 hb.2.1.1 hK hp (fun j=>(hSmall j).le) hEta hn mode hMode

end EulerLean.Patch.BootstrapChartConcentration
