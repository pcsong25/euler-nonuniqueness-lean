import EulerLean.Patch.BootstrapChartConcentration
import EulerLean.Patch.HierarchySourceDefectIntegrabilityC1

/-! Integrability of the actual rotation defect from the physical disk data
on any separated interval with positive action. This qualitative estimate
uses neither the rotation budget nor a future common bootstrap regime. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPhysicalRotationIntegral
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales ClusterCorrectedTransport
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry SourceNormalizationJetsC1
open HierarchySourceCurrentWeightedDefectC1 CorrectedEnergyStatic
open private canonical_physical_action from EulerLean.Patch.BootstrapChartConcentration
open scoped ENNReal Topology

theorem integrable {q L T g:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (h3:3≤q) (mode:Fin 2) (n:ℕ)
    (hT:0<T) (hT1:T≤1) (hg:0<g)
    (ha:∀t∈Icc (0:ℝ) T,1/2≤action q L n (tags h mode) t)
    (hs:∀t∈Icc (0:ℝ) T,∀i j:Fin 4,j≠i → g≤‖BootstrapFinitePair.centers h mode n t i-BootstrapFinitePair.centers h mode n t j‖):
    IntervalIntegrable (rotationDefect h mode n) volume 0 (T/tau q L n) := by
  let τ:=tau q L n
  let ρ:=d q L n
  let Ω:=(h.evolution mode).vorticity
  let Ω₀:=SignedHierarchyData.finiteDatum q L (N+1) (h.initialCenters mode)
  let μ:=canonicalTags h mode n
  let u:=fun t=>canonicalVelocity (Ω t)
  let V:=ClusterVarianceDynamics.exteriorField (fun j=>Gamma q L n*strength j) μ u
  let O:=SourceActionRotationC0.rotation τ ρ μ
  let S:=T/τ
  have hτ:0<τ:=tau_pos q L n
  have hS:0≤S:=div_nonneg hT.le hτ.le
  have hEnd:0+τ*S≤T:=by dsimp only [S];rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have unit:=on_unit h h3 mode
  have flow:=unit.1.restrict hT.le hT1
  have adv (i:Fin 4):= (unit.2.2 n i).1.restrict hT1
  have d₀ (i:Fin 4):=disk_properties h mode n i
  have meas (i:Fin 4):=IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (unit.2.2 n i).2.1 hT1
  have htotal:=TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) hT.le (fun _=>1)
    (μ:=fun _=>Ω) (μ₀:=fun _=>Ω₀) flow (fun _=>unit.2.1.restrict hT1)
    (fun _=>OriginalFiniteDiskNorms.mem_finite _ _ _ _ 1) (fun _=>OriginalFiniteDiskNorms.mem_finite _ _ _ _ ⊤)
  have he:ClusterVarianceDynamics.clusterVorticity (fun _:Unit=>(1:ℝ)) (fun _=>Ω)=Ω:=by
    funext t x;simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [he] at htotal
  obtain ⟨hc,U,hU,_,_,_,_,_,speed,_⟩:=htotal
  have hm:AEStronglyMeasurable (Function.uncurry u) (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=by
    simpa only [←Measure.prod_restrict,Measure.restrict_univ,Function.uncurry,u] using!
      hc.aestronglyMeasurable (μ:=(volume:Measure ℝ).prod (volume:Measure Plane)) (measurableSet_Icc.prod MeasurableSet.univ)
  have rotation:=SourceActionRotationC0.rotation_data hT hτ (d_pos q L n) flow adv (fun i=>(d₀ i).1 1)
    (fun i=>(d₀ i).2.2.2) meas hm hU speed (fun t ht=>by
      rw [canonical_physical_action h h3 mode n ⟨ht.1,ht.2.trans hT1⟩];exact ha t ht)
  have cluster:=TransportedClusterCanonicalRegularity.source_field_inputs hT.le (fun j=>Gamma q L n*strength j) flow
    adv (fun i=>(d₀ i).1 1) (fun i=>(d₀ i).1 ⊤)
  have fieldC:ContinuousOn (Function.uncurry V) (Icc (0:ℝ) T ×ˢ univ):=hc.sub cluster.1
  have same (t:ℝ) (ht:t∈Icc 0 T) (i:Fin 4):ClusterCorrectedTransport.centers μ i t=BootstrapFinitePair.centers h mode n t i:=
    integral_congr_ae (((unit.2.2 n i).2.2 t ⟨ht.1,ht.2.trans hT1⟩).mono fun x hx=>congrArg (fun a:ℝ=>a • x) hx)
  have mean:=SourceMeanNormalizationC0.source_data (τ:=τ) hT (d_pos q L n) (Gamma_pos q L n) rfl hS
    (by norm_num:(0:ℝ)≤0) hEnd hg strength flow adv (fun i=>(d₀ i).1 1) (fun i=>(d₀ i).1 ⊤)
    (fun i=>(d₀ i).2.2.2) meas hm hU speed
    (fun t ht i j hij=>by rw [same t ht i,same t ht j];exact hs t ht i j hij) rotation.2.1
    (D:=fun _=>Icc (0:ℝ) T ×ˢ univ) (fun _=>fieldC) (fun t ht _=>⟨ht,mem_univ _⟩)
  apply ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr mean.2.2.2.1).congr_uIoo
  rw [uIoo_of_le hS]
  intro s hs
  have ht:time 0 τ s∈Icc (0:ℝ) T:=⟨add_nonneg le_rfl (mul_nonneg hτ.le hs.1.le),
    by change 0+τ*s≤T;linarith only [mul_le_mul_of_nonneg_left hs.2.le hτ.le,hEnd]⟩
  have eext:ClusterVarianceDynamics.exteriorField strength (SourceNormalizationExteriorC1.components 0 τ ρ μ)
      (velocity 0 τ ρ u) s=velocity 0 τ ρ V s:=funext fun x=>
    (SourceNormalizationExteriorC1.transported_exteriorField (d_pos q L n) (Gamma_pos q L n) rfl 0 strength
      flow adv (fun i=>(d₀ i).1 1) (fun i=>(d₀ i).1 ⊤) s ht x).2.2
  have hid:=BootstrapChartConcentration.rotation_defect_eq h h3 mode n ⟨hs.1,hs.2.trans_le
    ((div_le_div_iff_of_pos_right hτ).mpr hT1)⟩
  change (PrescribedExteriorTransport.sourceDefect strength _ _ _ _ _ s:ℝ)=_ at hid ⊢
  simp only [PrescribedExteriorTransport.sourceDefect,PrescribedExteriorTransport.sourceRelativeVelocity,
    PrescribedExteriorTransport.sourcePointVelocity] at hid ⊢
  rw [←eext]
  exact hid

end EulerLean.Patch.BootstrapPhysicalRotationIntegral
