import EulerLean.Patch.HierarchyOutgoingPairConcentrationCostC1
import EulerLean.Patch.CanonicalPairNormalizedExteriorC1
import EulerLean.Patch.SourceNormalizedCentroidC1

/-!
# The actual hardcoded neutral-pair cost in original normalized densities

PDF23--25. Exact current singular rows identify the literal normalized
exterior. True weighted first integrals identify actual density centroids.
Equality on a genuine OPEN interior time neighborhood precedes every
material derivative; equality only at one time would not suffice.
No field/centroid/norm identity or budget is supplied by the caller.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyOutgoingPairLiteralCostC1
open Set Filter MeasureTheory Euler TransportMoment MaterialStreamHessian
open SourceNormalizationJetsC1
open scoped ENNReal Topology

private theorem budget_eq_of_closed_data {S r σ:ℝ}
    {b b':Fin 2→ℝ→Plane} {F G:ℝ→Plane→Plane}
    (hCenters:∀a∈Icc (0:ℝ) S,∀i,b i a=b' i a)
    (hFields:∀a∈Icc (0:ℝ) S,F a=G a) (hs:σ∈Ioo (0:ℝ) S) :
    NeutralPairSourceNorms.budget r b F σ=NeutralPairSourceNorms.budget r b' G σ:=by
  have hb:=hCenters σ (Ioo_subset_Icc_self hs)
  have hSlice:=hFields σ (Ioo_subset_Icc_self hs)
  have hN:SourceExteriorNormIdentification.neighborhood (2*r) b σ=
      SourceExteriorNormIdentification.neighborhood (2*r) b' σ:=by
    simp only [SourceExteriorNormIdentification.neighborhood,hb]
  have hPoint (i:Fin 2):PrescribedExteriorTransport.sourcePointVelocity NeutralPairCentroidDynamics.strengths b F σ i=
      PrescribedExteriorTransport.sourcePointVelocity NeutralPairCentroidDynamics.strengths b' G σ i:=by
    simp only [PrescribedExteriorTransport.sourcePointVelocity,hSlice,hb]
  have hMat (i:Fin 2) (x:Plane):materialJacobian (Function.uncurry F)
      (PrescribedExteriorTransport.sourcePointVelocity NeutralPairCentroidDynamics.strengths b F σ i) (σ,x)=
      materialJacobian (Function.uncurry G)
        (PrescribedExteriorTransport.sourcePointVelocity NeutralPairCentroidDynamics.strengths b' G σ i) (σ,x):=by
    have hNear:spatialJacobian (Function.uncurry F)=ᶠ[𝓝 (σ,x)] spatialJacobian (Function.uncurry G):=by
      have hOpen:{p:ℝ×Plane|p.1∈Ioo (0:ℝ) S}∈𝓝 (σ,x):=
        (isOpen_Ioo.preimage continuous_fst).mem_nhds hs
      filter_upwards [hOpen] with p hp
      change fderiv ℝ (F p.1) p.2=fderiv ℝ (G p.1) p.2
      rw [hFields p.1 (Ioo_subset_Icc_self hp)]
    unfold materialJacobian
    rw [hNear.fderiv_eq,hPoint]
  have hA:NeutralPairSourceNorms.spatialNorm r b F σ=NeutralPairSourceNorms.spatialNorm r b' G σ:=by
    simp only [NeutralPairSourceNorms.spatialNorm,NeutralPairSourceNorms.crossRatio,
      SourceExteriorNormIdentification.spatialNorm,spatialJacobian,Function.uncurry,hN,hSlice,hb]
  have hH:NeutralPairSourceNorms.hessianNorm r b F σ=NeutralPairSourceNorms.hessianNorm r b' G σ:=by
    simp only [NeutralPairSourceNorms.hessianNorm,SourceExteriorNormIdentification.hessianNorm,
      spatialHessian,spatialJacobian,Function.uncurry,hN,hSlice]
  have hB:NeutralPairSourceNorms.materialNorm r b F σ=NeutralPairSourceNorms.materialNorm r b' G σ:=by
    simp only [NeutralPairSourceNorms.materialNorm,SourceExteriorNormIdentification.materialNorm,hN,hMat]
  simp only [NeutralPairSourceNorms.budget,hA,hB,hH]

theorem cost_bound {T q L δ c rNorm s ellCenter ell₀ ap K S:ℝ} {n N:ℕ}
    (hT:0<T) (hT1:T≤1) (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0<δ) (hδmax:δ≤1/64)
    (hcGap:0<c) (hc1:c≤1) (hr:0<rNorm) (hmargin:3*(Scales.d q L n*rNorm)+s<ellCenter)
    (hnN:n≤N) (hrmax:3*(Scales.d q L n*rNorm)≤δ*Scales.R L n)
    (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1) (P:Finset (Fin 4))
    {Z:ℝ→Plane} (hZ:ContinuousOn Z (Icc (0:ℝ) T))
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀k≤N,∀j,Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit:Ω₀=ᵐ[volume]HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1:∀k≤N,∀j,MemLp (μ₀ k j) 1 volume)
    (hTop:∀k≤N,∀j,MemLp (μ₀ k j) ⊤ volume)
    (hpos:∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),0≤μ₀ k j y)
    (hmass:∀k≤N,∀j,(∫y:Plane,μ₀ k j y)=1)
    (hCS:∀k≤N,∀j,HasCompactSupport (μ₀ k j))
    (hμ:∀k≤N,∀j,AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hcarrier:∀t∈Icc (0:ℝ) T,∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j t y=0)
    (hPoint:∀t∈Ioo (0:ℝ) T,∀i∈P,∀j∈P.erase i,
      c*Scales.d q L n≤‖centroid (μ n i) t-centroid (μ n j) t‖)
    (hPatch:∀t∈Ioo (0:ℝ) T,∀i∈P,∀j∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),
      μ n j t y≠0→c*Scales.d q L n≤‖centroid (μ n i) t-y‖)
    (hSameRemote:∀t∈Ioo (0:ℝ) T,∀k∈(Finset.range (N+1)).erase n,∀l:Fin 4,
      ∀ᵐy∂(volume:Measure Plane),μ k l t y≠0→∀j∈Finset.univ.erase l,
        ∀ᵐz∂(volume:Measure Plane),μ k j t z≠0→c*Scales.d q L k≤‖y-z‖)
    (hlocal:∀t∈Icc (0:ℝ) T,∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ n l) t) s→μ n l t y=0)
    (hsep:∀t∈Icc (0:ℝ) T,∀j∈P,∀l∈Finset.univ\P,
      ellCenter≤‖centroid (μ n j) t-centroid (μ n l) t‖)
    (tin:ℝ) (htin:0≤tin) (hS:0≤S) (hEnd:tin+Scales.tau q L n*S≤T)
    (e:Fin 2≃P) (hP:P={0,2}∨P={1,3}) (hell₀:0<ell₀)
    (hPair:∀t∈Icc (0:ℝ) T,ell₀≤‖centroid (μ n (e 0)) t-centroid (μ n (e 1)) t‖)
    (hap:0<ap) (hapmax:ap≤1/2) (hSmall:rNorm≤min (1/4) (ap/8))
    (hMargin:2*Scales.d q L n≤δ*Scales.R L n)
    (hK:1≤K) (D:ℝ→ℝ) (hD:ContinuousOn D (Icc (0:ℝ) S))
    (hLower:∀σ∈Icc (0:ℝ) S,c*(K+σ)≤D σ)
    (hD4:∀σ∈Ioo (0:ℝ) S,4≤D σ)
    (hCore:∀σ∈Ioo (0:ℝ) S,∀j,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ n j) (time tin (Scales.tau q L n) σ))
        (Scales.d q L n*rNorm)→μ n j (time tin (Scales.tau q L n) σ) y=0)
    (hOutgoing:∀σ∈Ioo (0:ℝ) S,
      let BN:=fun j:Fin 4=>(Scales.d q L n)⁻¹ • centroid (μ n j) (time tin (Scales.tau q L n) σ)
      D σ≤‖Vortex.GeneralPairs.q BN‖ ∧ ap≤‖Vortex.GeneralPairs.d₁ BN‖ ∧ ‖Vortex.GeneralPairs.d₁ BN‖≤2 ∧
      ap≤‖Vortex.GeneralPairs.d₂ BN‖ ∧ ‖Vortex.GeneralPairs.d₂ BN‖≤2)
    (hSigns:∀i,ε (e i)=NeutralPairCentroidDynamics.strengths i) :
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let ν:=SourceNormalizationExteriorC1.components tin τ d (fun i:Fin 2=>μ n (e i))
    let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField NeutralPairCentroidDynamics.strengths ν un
    let b:=ClusterCorrectedTransport.centers ν
    let C:=2*((67360+6144/ap+16384)/(c^6*K))+
      2*((64+131072/c+256+256^2)*Scales.h L^Scales.beta q)
    (∀σ∈Icc (0:ℝ) S,∀i,
      Integrable (fun x:Plane=>μ n (e i) (time tin τ σ) x • x) volume ∧
      Integrable (fun y:Plane=>ν i σ y • y) volume ∧
      b i σ=d⁻¹ • centroid (μ n (e i)) (time tin τ σ)) ∧
    (∀σ∈Icc (0:ℝ) S,∀y:Plane,
      Integrable (fun x:Plane=>(∑l∈P,(Scales.Gamma q L n*ε l)*μ n l (time tin τ σ) x) • kernel (d • y-x)) volume ∧
      Integrable (fun z:Plane=>ClusterVarianceDynamics.clusterVorticity NeutralPairCentroidDynamics.strengths ν σ z • kernel (y-z)) volume ∧
      Vn σ y=velocity tin τ d (CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) ε (μ n) Ω P) σ y) ∧
    Integrable (NeutralPairSourceNorms.budget rNorm b Vn) ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    (∫σ in 0..S,NeutralPairSourceNorms.budget rNorm b Vn σ)≤C :=by
  dsimp only
  let d:=Scales.d q L n
  let Γ:=Scales.Gamma q L n
  let τ:=Scales.tau q L n
  let ν:=SourceNormalizationExteriorC1.components tin τ d (fun i:Fin 2=>μ n (e i))
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField NeutralPairCentroidDynamics.strengths ν un
  let b:=ClusterCorrectedTransport.centers ν
  let bp:=fun i:Fin 2=>centroid (μ n (e i))
  let bn:=centers tin τ d bp
  let F:=CanonicalPairExteriorMaterialC1.field Γ ε (μ n) Ω P
  let Fn:=velocity tin τ d F
  have hd:0<d:=Scales.d_pos q L n
  have hΓ:0<Γ:=Scales.Gamma_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hTime (σ:ℝ) (hs:σ∈Icc (0:ℝ) S):time tin τ σ∈Icc (0:ℝ) T:=by
    exact ⟨add_nonneg htin (mul_nonneg hτ.le hs.1),
      (add_le_add (le_refl tin) (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd⟩
  have hMom (i:Fin 2):=SourceNormalizedCentroidC1.source_data hT hd hτ hS htin hEnd
    hflow hΩtr hΩ1 hΩTop (htr n hnN (e i)) (h1 n hnN (e i)) (hTop n hnN (e i))
      (hCS n hnN (e i)) (hμ n hnN (e i))
  have hCenters:∀σ∈Icc (0:ℝ) S,∀i,b i σ=bn i σ:=by
    intro σ hs i
    exact ((hMom i).2.2.1 σ hs).2.2
  have hCan (σ:ℝ) (hs:σ∈Icc (0:ℝ) S) (y:Plane):=
    CanonicalPairNormalizedExteriorC1.transported_exterior (τ:=τ) hd hΓ rfl tin ε P e hSigns hflow
      (μ n) (μ₀ n) (fun l _=>htr n hnN l) (fun l _=>h1 n hnN l) (fun l _=>hTop n hnN l)
      σ (hTime σ hs) y
  have hFields:∀σ∈Icc (0:ℝ) S,Vn σ=Fn σ:=by
    intro σ hs
    exact funext (fun y=>(hCan σ hs y).2.2)
  have hEqOpen:NeutralPairSourceNorms.budget rNorm b Vn=ᵐ[
      (volume:Measure ℝ).restrict (Ioo 0 S)] NeutralPairSourceNorms.budget rNorm bn Fn:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hs
    exact budget_eq_of_closed_data hCenters hFields hs
  have hEqClosed:NeutralPairSourceNorms.budget rNorm b Vn=ᵐ[
      (volume:Measure ℝ).restrict (Icc 0 S)] NeutralPairSourceNorms.budget rNorm bn Fn:=by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hEqOpen
  have hActual:=HierarchyOutgoingPairConcentrationCostC1.cost_bound hT hT1 hq hL hScale hδ hδmax
    hcGap hc1 hr hmargin hnN hrmax ε hε P hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass
    hCS hμ hcarrier hPoint hPatch hSameRemote hlocal hsep tin htin hS hEnd e hP hell₀ hPair
    hap hapmax hSmall hMargin hK D hD hLower hD4 hCore hOutgoing
  dsimp only at hActual
  have hw:(fun i:Fin 2=>ε (e i))=NeutralPairCentroidDynamics.strengths:=funext hSigns
  rw [hw] at hActual
  have hI:Integrable (NeutralPairSourceNorms.budget rNorm bn Fn)
      ((volume:Measure ℝ).restrict (Icc 0 S)):=hActual.2.2.2.2.2.1
  have hI':Integrable (NeutralPairSourceNorms.budget rNorm b Vn)
      ((volume:Measure ℝ).restrict (Icc 0 S)):=hI.congr hEqClosed.symm
  refine ⟨fun σ hs i=>(hMom i).2.2.1 σ hs,hCan,hI',?_⟩
  have hEqO:=hEqClosed.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
  rw [intervalIntegral.integral_congr_ae_restrict (by simpa only [uIoc_of_le hS] using hEqO)]
  exact hActual.2.2.2.2.2.2

end EulerLean.Patch.HierarchyOutgoingPairLiteralCostC1
